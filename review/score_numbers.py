"""Read the published numerals from the score and clock proof sources."""

import json
import re
import sys
from pathlib import Path


def read_numbers(source, line):
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(50000)

    def natural(path, name):
        text = source("src/" + path + ".lean").decode()
        m = re.search(rf"^def {name} : Nat := (0x[0-9a-fA-F]+|[0-9]+)\s*$", text, re.M)
        if not m:
            raise ValueError(f"Missing numeral {name} in {path}")
        return int(m[1], 0)

    data = "score/Data125" if line == 125 else "gscore/Prefix"
    low = "score/LowCheck125" if line == 125 else "gscore/LowCheck"
    level = natural(data, "hitLevel")
    exponent = natural(data, "hitExponent")
    second = exponent + (30714 if line == 125 else 4605)
    dec = natural(f"score/DecimalCert{line}", "decimalLength")
    shift = 10276 if line == 125 else 1556
    prefix = natural("writer/Definitions", "baseSum") >> shift
    if prefix.bit_length() != (20439 if line == 125 else 3048):
        raise ValueError("Unexpected leading digit count")
    suffix = natural(low, "scoreLow")
    power = natural(low, "weightLow" if line == 125 else "powerLow")
    if suffix >= 2**3072 or power >= 2**3071:
        raise ValueError("Unexpected residue")
    bit_length_low = (power + (11 if line == 125 else 10)) % 2**3071
    return dict(
        line=line,
        startup_steps=182882 if line == 125 else 53561,
        hit_level=str(level),
        post_anchor_exponent=str(exponent),
        binary_length_of_binary_length=str(second),
        decimal_length_of_decimal_length=str(dec),
        leading_score_bits=prefix.bit_length(),
        leading_score_hex=hex(prefix),
        trailing_3072_score_bits_hex=f"0x{suffix:0768x}",
        binary_length_mod_2_to_3071_hex=f"0x{bit_length_low:0768x}",
    )


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    record = json.loads((here / "numbers.json").read_text())
    if record != read_numbers(lambda p: (here / p).read_bytes(), record["line"]):
        raise SystemExit("Numeral transcription mismatch")
    print("Numerals match the sources for line", record["line"])
