/*
 * Copyright (C) 2013-2026 The JavaParser Team.
 *
 * This file is part of JavaParser.
 *
 * JavaParser can be used either under the terms of
 * a) the GNU Lesser General Public License as published by
 *     the Free Software Foundation, either version 3 of the License, or
 *     (at your option) any later version.
 * b) the terms of the Apache License
 *
 * You should have received a copy of both licenses in LICENCE.LGPL and
 * LICENCE.APACHE. Please refer to those files for details.
 *
 * JavaParser is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 */

package com.github.javaparser.printer;

import static org.junit.jupiter.api.Assertions.*;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.printer.configuration.ConfigurationOption;
import com.github.javaparser.printer.configuration.DefaultConfigurationOption;
import com.github.javaparser.printer.configuration.DefaultPrinterConfiguration;
import com.github.javaparser.printer.configuration.DefaultPrinterConfiguration.ConfigOption;
import com.github.javaparser.printer.configuration.Indentation;
import com.github.javaparser.printer.configuration.PrettyPrinterConfiguration;
import com.github.javaparser.printer.configuration.PrinterConfiguration;
import com.github.javaparser.utils.LineSeparator;
import java.util.Optional;
import org.junit.jupiter.api.Test;

class PrinterConfigurationTest {

    private Optional<ConfigurationOption> getOption(PrinterConfiguration config, ConfigOption cOption) {
        return config.get(new DefaultConfigurationOption(cOption));
    }

    @Test
    void testDefaultConfigurationAndValue() {
        PrinterConfiguration config = new DefaultPrinterConfiguration();
        assertTrue(getOption(config, ConfigOption.PRINT_COMMENTS).isPresent());
        assertTrue(getOption(config, ConfigOption.PRINT_JAVADOC).isPresent());
        assertTrue(getOption(config, ConfigOption.SPACE_AROUND_OPERATORS).isPresent());
        assertTrue(getOption(config, ConfigOption.INDENT_CASE_IN_SWITCH).isPresent());
        assertTrue(getOption(config, ConfigOption.MAX_ENUM_CONSTANTS_TO_ALIGN_HORIZONTALLY)
                .isPresent());
        assertTrue(getOption(config, ConfigOption.END_OF_LINE_CHARACTER).isPresent());
        // values
        assertEquals(
                getOption(config, ConfigOption.MAX_ENUM_CONSTANTS_TO_ALIGN_HORIZONTALLY)
                        .get()
                        .asValue(),
                Integer.valueOf(5));
        assertEquals(
                getOption(config, ConfigOption.MAX_ENUM_CONSTANTS_TO_ALIGN_HORIZONTALLY)
                        .get()
                        .asValue(),
                Integer.valueOf(5));
        assertTrue(getOption(config, ConfigOption.MAX_ENUM_CONSTANTS_TO_ALIGN_HORIZONTALLY)
                        .get()
                        .asValue()
                == Integer.valueOf(5));
        assertEquals(
                getOption(config, ConfigOption.END_OF_LINE_CHARACTER).get().asString(),
                LineSeparator.SYSTEM.asRawString());
    }

    @Test
    void testConfigurationError() {
        PrinterConfiguration config = new DefaultPrinterConfiguration();
        // verify configuration error case
        assertThrows(IllegalArgumentException.class, () -> {
            getOption(config, ConfigOption.PRINT_COMMENTS).get().asValue();
        });

        // verify currentValue assignment: example we cannot assign a string to a boolean
        assertThrows(IllegalArgumentException.class, () -> {
            config.addOption(new DefaultConfigurationOption(ConfigOption.PRINT_COMMENTS, "1"));
        });
    }

    @Test
    void testUpdatedConfigurationOption() {
        PrinterConfiguration config = new DefaultPrinterConfiguration();
        // change the default currentValue of the MAX_ENUM_CONSTANTS_TO_ALIGN_HORIZONTALLY option
        getOption(config, ConfigOption.MAX_ENUM_CONSTANTS_TO_ALIGN_HORIZONTALLY)
                .get()
                .value(2);
        // verify the currentValue is updated
        assertEquals(
                getOption(config, ConfigOption.MAX_ENUM_CONSTANTS_TO_ALIGN_HORIZONTALLY)
                        .get()
                        .asValue(),
                Integer.valueOf(2));
    }

    @Test
    void testRemoveOption() {
        PrinterConfiguration config = new DefaultPrinterConfiguration();
        assertTrue(getOption(config, ConfigOption.PRINT_COMMENTS).isPresent());
        assertTrue(getOption(config, ConfigOption.END_OF_LINE_CHARACTER).isPresent());
        // remove option PRINT_COMMENTS
        config.removeOption(new DefaultConfigurationOption(ConfigOption.PRINT_COMMENTS));
        assertFalse(getOption(config, ConfigOption.PRINT_COMMENTS).isPresent());
        // remove option with currentValue
        config.removeOption(new DefaultConfigurationOption(ConfigOption.END_OF_LINE_CHARACTER, "\n"));
        assertFalse(getOption(config, ConfigOption.END_OF_LINE_CHARACTER).isPresent());
    }

    @Test
    void testIndentationIsNotSharedBetweenConfigurations() {
        PrettyPrinterConfiguration customConfiguration = new PrettyPrinterConfiguration();
        customConfiguration.setIndentSize(2);
        // the configuration which has been changed keeps the requested size
        assertEquals(2, customConfiguration.getIndentSize());

        // a configuration created afterwards must still use the default indentation
        Indentation indentation = getOption(new DefaultPrinterConfiguration(), ConfigOption.INDENTATION)
                .get()
                .asValue();
        assertEquals(4, indentation.getSize());
        assertEquals("    ", indentation.getIndent());
    }

    @Test
    void testSettingIndentSizeDoesNotLeakToOtherPrinters() {
        CompilationUnit cu = StaticJavaParser.parse("class A {\n    void m() {\n        int x = 1;\n    }\n}\n");

        PrettyPrinterConfiguration customConfiguration = new PrettyPrinterConfiguration();
        customConfiguration.setIndentSize(2);
        String custom = new DefaultPrettyPrinter(customConfiguration).print(cu.clone());
        assertTrue(custom.contains("\n  void m()"), custom);
        assertTrue(custom.contains("\n    int x = 1;"), custom);

        String defaultPrinted = new DefaultPrettyPrinter().print(cu.clone());
        assertTrue(defaultPrinted.contains("\n    void m()"), defaultPrinted);
        assertTrue(defaultPrinted.contains("\n        int x = 1;"), defaultPrinted);
        assertTrue(normalize(cu.toString()).contains("\n    void m()"), cu.toString());
    }

    private static String normalize(String source) {
        return source.replace("\r\n", "\n").replace('\r', '\n');
    }
}
