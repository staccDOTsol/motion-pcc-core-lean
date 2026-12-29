> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# motion-pcc-core-lean

Standalone, zero-import Lean `v4.37.1` formalization of the exact Johnson-scheme motion ratio bounds, Theorem 1.1 parameter scaling, and zero-axiom verification of the rank-3 Paley association scheme `srg(5, 2, 0, 1)` from:

- Bohdan Kivva, *"Motion of primitive coherent configurations"*, `arXiv:2612.45366v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Scope

This file formalizes the core motion-ratio, parameter-scaling, and rank-3 scheme examples with zero external dependencies (`0` imports, `0` `set_option`, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`):

- Johnson scheme `J(m, k)` transposition motion ratio: `johnson_motion_ratio_le`, `johnson_motion_ratio_lt`, and `johnson_k2_motion_lt_four_over_m`.
- Theorem 1.1 parameter scaling (`gamma(d) = 10^(-16) * d^(-9)`, `n_0(d) = (10^15 * d^8 + 1)^2`): `thm_main_motion_margin` and `params_mono`.
- Zero-axiom verification of `C_5` as a symmetric rank-3 association scheme `srg(5, 2, 0, 1)` (`c5_is_rank3_srg_5_2_0_1`) and its reflection automorphism moving `4` vertices (`c5_reflection_aut_moves_4`).

It does not formalize the general motion lower bound for arbitrary non-sandwich primitive coherent configurations.

## Theorems and Axioms

Verified with `lean -DautoImplicit=false MotionPCCCore.lean` on Lean `v4.37.1` (`0` errors, `0` warnings).

| Theorem (`MotionPCCCore.*`) | Axioms |
| --- | --- |
| `c5_is_rank3_srg_5_2_0_1` | none (`0` axioms) |
| `c5_reflection_aut_moves_4` | none (`0` axioms) |
| `johnson_motion_ratio_le` | `[propext, Classical.choice, Quot.sound]` |
| `johnson_motion_ratio_lt` | `[propext, Classical.choice, Quot.sound]` |
| `johnson_k2_motion_lt_four_over_m` | `[propext, Classical.choice, Quot.sound]` |
| `thm_main_motion_margin` | `[propext, Classical.choice, Quot.sound]` |
| `params_mono` | `[propext, Classical.choice, Quot.sound]` |

## Reproduce

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MotionPCCCore.lean
sha256sum -c SHA256SUMS.txt
```
