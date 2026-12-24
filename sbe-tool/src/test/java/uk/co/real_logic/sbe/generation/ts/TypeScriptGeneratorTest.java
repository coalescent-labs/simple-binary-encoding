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
package uk.co.real_logic.sbe.generation.ts;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import uk.co.real_logic.sbe.Tests;
import uk.co.real_logic.sbe.ir.Ir;
import uk.co.real_logic.sbe.xml.IrGenerator;
import uk.co.real_logic.sbe.xml.ParserOptions;

import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static uk.co.real_logic.sbe.xml.XmlSchemaParser.parse;

class TypeScriptGeneratorTest
{
    @Test
    void shouldNotDependOnTheAgronaPackage(@TempDir final Path dir) throws Exception
    {
        final Ir ir;
        try (InputStream in = Tests.getLocalResource("code-generation-schema.xml"))
        {
            ir = new IrGenerator().generate(parse(in, ParserOptions.builder().stopOnError(true).build()));
        }
        new TypeScriptGenerator(ir, new TypeScriptOutputManager(dir.toString(), ir.applicableNamespace())).generate();

        assertTrue(Files.readString(dir.resolve("agrona.g.ts")).contains("class DefaultMutableDirectBuffer"));
        final List<Path> codecs;
        try (Stream<Path> files = Files.list(dir.resolve("code_generation_test")))
        {
            codecs = files.filter((file) -> file.toString().endsWith("coder.g.ts")).toList();
        }
        assertTrue(codecs.size() > 0);
        for (final Path codec : codecs)
        {
            final List<String> imports =
                Files.readAllLines(codec).stream().filter((line) -> line.startsWith("import * as agrona")).toList();
            assertEquals(List.of("import * as agrona from \"../agrona.g\";"), imports, codec.toString());
        }
    }
}
