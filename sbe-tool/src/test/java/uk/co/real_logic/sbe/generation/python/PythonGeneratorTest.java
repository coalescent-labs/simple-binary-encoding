/*
 * Copyright 2013-2025 Real Logic Limited.
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */
package uk.co.real_logic.sbe.generation.python;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import uk.co.real_logic.sbe.Tests;
import uk.co.real_logic.sbe.ir.Ir;
import uk.co.real_logic.sbe.xml.IrGenerator;
import uk.co.real_logic.sbe.xml.MessageSchema;
import uk.co.real_logic.sbe.xml.ParserOptions;

import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static uk.co.real_logic.sbe.xml.XmlSchemaParser.parse;

class PythonGeneratorTest
{
    @Test
    void shouldReadBackTheFlagsOfASet(@TempDir final Path dir) throws Exception
    {
        generateAndRun(dir, """
            from code_generation_test.OptionalExtrasEncoder import OptionalExtrasEncoder
            from code_generation_test.OptionalExtrasDecoder import OptionalExtrasDecoder

            buffer = bytearray(16)
            encoder = OptionalExtrasEncoder().wrap(buffer, 4)
            decoder = OptionalExtrasDecoder().wrap(buffer, 4)
            assert decoder.is_empty()
            encoder.sports_pack(True)
            assert not decoder.is_empty()
            assert decoder.sports_pack() and not decoder.sun_roof() and not decoder.cruise_control()
            encoder.sports_pack(False)
            assert decoder.is_empty() and not decoder.sports_pack()
            """);
    }

    @Test
    void shouldReadBackAFixedLengthString(@TempDir final Path dir) throws Exception
    {
        generateAndRun(dir, """
            from code_generation_test.CarDecoder import CarDecoder
            from code_generation_test.CarEncoder import CarEncoder

            buffer = bytearray(b"x" * 128)
            offset = 8 + CarDecoder.vehicle_code_encoding_offset()
            decoder = CarDecoder().wrap(buffer, 8, CarDecoder.BLOCK_LENGTH, CarDecoder.SCHEMA_VERSION)
            for value in ("", "abc", "abcdef"):
                CarEncoder().wrap(buffer, 8).vehicle_code_string(value)
                assert buffer[offset - 1: offset + 7] == b"x" + value.encode().ljust(6, b"\\0") + b"x"
                assert decoder.vehicle_code_string() == value
            """);
    }

    @Test
    void shouldWriteToTheLastWrappedBufferEvenIfItEqualsThePreviousOne(@TempDir final Path dir) throws Exception
    {
        generateAndRun(dir, """
            from code_generation_test.CarEncoder import CarEncoder
            from code_generation_test.OptionalExtrasEncoder import OptionalExtrasEncoder

            first, second = bytearray(128), bytearray(128)
            car = CarEncoder().wrap(first, 0).wrap(second, 0)
            car.serial_number(7)
            assert not any(first) and any(second)

            first, second = bytearray(8), bytearray(8)
            OptionalExtrasEncoder().wrap(first, 0).wrap(second, 0).sports_pack(True)
            assert not any(first) and any(second)
            """);
    }

    private static void generateAndRun(final Path dir, final String script) throws Exception
    {
        final Ir ir;
        try (InputStream in = Tests.getLocalResource("code-generation-schema.xml"))
        {
            final MessageSchema schema = parse(in, ParserOptions.builder().stopOnError(true).build());
            ir = new IrGenerator().generate(schema);
        }
        new PythonGenerator(ir, new PythonOutputManager(dir.toString(), ir.applicableNamespace())).generate();

        final ProcessBuilder builder = new ProcessBuilder("python3", "-c", script).redirectErrorStream(true);
        builder.environment().put("PYTHONPATH", dir.toString());
        final Process python = builder.start();
        final String output = new String(python.getInputStream().readAllBytes(), StandardCharsets.UTF_8);

        assertEquals(0, python.waitFor(), output);
    }
}
