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

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

import static org.junit.jupiter.api.Assertions.assertEquals;

class TypeScriptUtilTest
{
    @ParameterizedTest
    @CsvSource({ "UTF-8,UTF-8", "utf8,UTF-8", "US-ASCII,US-ASCII", "ASCII,US-ASCII", "ISO-8859-1,ISO-8859-1",
        "windows-1252,windows-1252" })
    void shouldUseTheCharsetNamesThatTextDecoderAccepts(final String encoding, final String expected)
    {
        assertEquals(expected, TypeScriptUtil.charset(encoding));
    }
}
