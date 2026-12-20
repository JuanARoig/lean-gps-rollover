# GPS week rollover in Lean 4

[![Verify](https://github.com/JuanARoig/lean-gps-rollover/actions/workflows/ci.yml/badge.svg)](https://github.com/JuanARoig/lean-gps-rollover/actions/workflows/ci.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-315c83)](lean-toolchain)
[![MITNC-1.0](https://img.shields.io/badge/license-MITNC--1.0-86432c)](LICENSE)

**A GPS receiver reads week zero. Is it 1980, 1999, 2019, or another rollover?**
All three dates can produce the same ten bits. A receiver needs independent
information about the date to recover the full week.

This project gives an executable decoder and proves exactly how accurate a
reference week must be to guarantee recovery. The proofs work for any field width
and use only Lean's core library.

| GPS transmission week | Field width | Repeats every | Largest guaranteed error radius |
| --- | ---: | ---: | ---: |
| LNAV, subframe 1 | 10 bits | 1,024 weeks | 511 weeks |
| CNAV, message type 10 | 13 bits | 8,192 weeks | 4,095 weeks |

The radius is an **inclusive** bound in whole weeks. The guarantee assumes the
true week lies within that bound. A stale reference can give a unique but wrong answer.

## Try the decoder

Install [Lean via elan](https://lean-lang.org/install/). The project pins its toolchain
and has no external package dependencies.

```sh
git clone https://github.com/JuanARoig/lean-gps-rollover.git
cd lean-gps-rollover
lake build
lake exe gpsweek lnav 0 near 2047 1
```

The result is `unique 2048`. The receiver allows weeks 2046 through 2048.
Only the last one transmits zero.

| Arguments after `lake exe gpsweek` | Output | What changed |
| --- | --- | --- |
| `lnav 1023 near 2048 1` | `unique 2047` | The last week before rollover is still possible. |
| `lnav 0 near 1536 511` | `no match` | The supplied bound rules out both nearby zeros. |
| `lnav 0 near 1536 512` | `ambiguous 1024 2048` | The two endpoints now have identical fields. |
| `lnav 0 window 1024 2047` | `unique 1024` | Exactly one period of consecutive weeks. |
| `cnav 0 window 8191 8193` | `unique 8192` | The same calculation works with 13 bits. |

Supply the unsigned decimal field after `lnav` or `cnav`. Use `near REFERENCE RADIUS`
for an error bound or `window FIRST LAST` for explicit inclusive endpoints.
The lower bound clips at GPS week zero. An ambiguous result lists the **first two**
matching weeks, even if more exist. All three outcomes exit successfully.
Malformed inputs, reversed windows and out-of-range fields exit with status 2.

## Why the limit is sharp

![Weeks 1024 and 2048 both transmit zero and lie 512 weeks from reference week 1536.](half-period.svg)

For a field of width $b$, put $P = 2^b$. Full week $w$ transmits $w \bmod P$.
Given a field value $f$ and an inclusive window $[L,H]$, the decoder computes

$$a = L + ((f + P - (L \bmod P)) \bmod P).$$

This is the first matching week at or after $L$. Adding $P$ before the subtraction
keeps the intermediate value nonnegative. Checking $a$ and $a+P$ against $H$
distinguishes zero, one and multiple matches without scanning the window.

**For every possible week in the window**, decoding is possible exactly when
$H < L + P$. If the window is wider, the weeks $L$ and $L+P$ have identical bits.
A particular field can still have a unique match in such a window.

**For every possible reference**, an error radius $r$ works exactly when $2r < P$.
At $r = 512$ the same LNAV field zero and the same reference 1536 can describe
both 1024 and 2048. No algorithm that sees just those inputs can always pick the
right one. A receiver with extra information can narrow the window.

## Proofs and checks

The [Lean source](GpsRollover.lean) contains 18 named theorems. The definitions
use `Nat` for full weeks and `BitVec bits` for the transmitted field.

| Theorem | Guarantee |
| --- | --- |
| `readField_iff` | A successful numeric conversion preserves the supplied value exactly. |
| `separated` | Distinct weeks with the same field differ by at least one period. |
| `resolve_correct` | All three outcomes satisfy their specifications, including the ordering of ambiguity witnesses. |
| `resolve_unique_iff` | The decoder returns a given week precisely when it is the sole candidate. |
| `recoverable_iff` | An exact criterion for the existence of any decoder on a fixed window. |
| `resolveNear_encode`, `guaranteed_iff` | The implementation achieves the optimal uniform error bound. |
| `half_period_tie`, `lnav_limit`, `cnav_limit` | The boundary counterexample and the two GPS limits. |

```sh
lake test                         # Examples and 71,854 comparisons with a direct scan
lake env lean Audit.lean          # Inspect theorem dependencies
bash verify.sh                    # Complete Linux checks, including the two commands above
```

[Tests.lean](Tests.lean) checks both GPS formats and exhaustively compares small
counter widths against direct enumeration. [Audit.lean](Audit.lean) allows only
`propext`, `Classical.choice`, and `Quot.sound` as axioms.
The [verification script](verify.sh) also tests the [command line](Main.lean),
replays the module with Lean's kernel checkers and sends the exported proof
dependencies to Con-Ron, Con-Leche and Nanoda.

## Scope and sources

The model starts with the transmission week field for a GPS data interval.
The proofs cover week arithmetic and the decoder. They assume correct reception
and independent bounds. Signal processing, clock accuracy, calendar conversion,
leap seconds and the command-line parser are outside the proofs.

- [IS-GPS-200N](https://www.navcen.uscg.gov/sites/default/files/pdf/gps/IS-GPS-200N.pdf),
  §§20.3.3.3.1.1 and 30.3.3.1.1.1, specifies the two transmission week fields.
- [GPS.gov on week number rollover](https://www.gps.gov/news/gps-week-number-rollover)
  describes the 1999 and 2019 rollovers and the modernized signal.

## License

Copyright © 2026 Juan Andres Roig. This project uses the
[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE), a source-available license
with an exclusion for Anthropic and related parties. See the
[original license template](https://github.com/the-shop/mitnc).
