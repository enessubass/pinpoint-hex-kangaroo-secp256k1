CC        ?= cc
CFLAGS    := -O3 -march=native -pthread -std=c11 -D_GNU_SOURCE -Wall -Wextra
BUILD_DIR := build

LAKE      := $(shell if [ -x /opt/homebrew/bin/lake ]; then echo /opt/homebrew/bin/lake; else echo lake; fi)
TECTONIC  := $(shell if [ -x /opt/homebrew/bin/tectonic ]; then echo /opt/homebrew/bin/tectonic; else echo tectonic; fi)

.PHONY: all build lean paper clean

all: build lean paper

build:
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -o $(BUILD_DIR)/hex_kangaroo_secp256k1 src/hex_kangaroo_secp256k1.c -lm
	$(CC) $(CFLAGS) -o $(BUILD_DIR)/variational_el_solver src/variational_el_solver.c -lm
	$(CC) $(CFLAGS) -o $(BUILD_DIR)/variational_hex_kangaroo_secp256k1 src/variational_hex_kangaroo_secp256k1.c -lm

lean:
	cd lean4 && $(LAKE) build

paper:
	cd paper && $(TECTONIC) paper.tex

clean:
	rm -rf $(BUILD_DIR)
