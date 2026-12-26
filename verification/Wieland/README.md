# The Wieland obstruction in HTT 7.2.2.31

[Main Lean statement](proofs/WielandResult.lean) · [Verification record](verification.log) · [Provider revisions](providers.json) · [Source in HTT, pp. 736–737](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)

This is a compatibility check for [the Wieland workstream](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3905). It combines nine exact revisions in a disposable Book checkout. Their source changes are still subject to upstream review and integration. This check carries no ledger credit.

## Conditional theorem

Fix a prime p, a small path-connected compactly generated weak Hausdorff space K, and a point x. The theorem `WielandResult.obstruction` has three mathematical inputs at x.

1. The actual compact-open space of based maps from the realization of B(ℤ/p) to K is weakly contractible. This is the required pointed Sullivan input.
2. Each element of each positive homotopy group of K at x is killed by some power of p. The exponent can vary with the element.
3. Some positive homotopy group at x contains an element different from the identity.

The original constant-loop sheaf morphism becomes invertible on the filtered projection stalk and is ∞-connective. It fails to be invertible in sheaves and at every orbit. The original sheaf ∞-topos fails hypercompleteness and every uniform local homotopy-dimension bound. For every final sheaf vertex and every proposed global bound there is a sheaf, connective to that degree over the final vertex, with no global section.

**What remains open.** These Lean files do not exhibit a single coefficient space meeting the three assumptions. In particular they do not prove the Sullivan theorem or the required Moore-space facts. The full Warning also needs separate arguments for the original site's 1-localicity and the native cohomological dimension comparison. The ordinary and ∞-categorical calculations have different scopes.

## Proof outline

- [BasepointTorsion](proofs/BasepointTorsion.lean) proves the multiplicative change of basepoint, including degree one. [Applied](proofs/Applied.lean) uses the actual period restrictions and fills each finite boundary at a sufficiently late level.
- [WielandEvaluation](proofs/WielandEvaluation.lean) identifies evaluation as a Kan fibration through the realization comparison and proves the induced section on the singular colimits is a geometric weak equivalence.
- [WielandConstantLoopStalk](proofs/WielandConstantLoopStalk.lean) identifies that section with the image of the sheaf edge under the actual stalk. [WielandConclusion](proofs/WielandConclusion.lean) supplies descent from the single cyclic test.
- [PointedWitness](proofs/PointedWitness.lean) tests noninvertibility and the local dimension assertion. [LevelZero](proofs/LevelZero.lean), [GlobalDimension](proofs/GlobalDimension.lean) and [GlobalWitness](proofs/GlobalWitness.lean) use sections at the terminal orbit to exclude each global bound.

## Source revisions

The base is Book `49aa15618acb953ee3f1f2df92f300e5260f7d8f`. Apply only the library paths in each delta in the listed order. For #2166 the delta starts at `bc43403cd19af649d796949ebb1c4121d042bc77`. The other deltas start at the Book base. This gives [25 target modules](targets.txt) and the pre-generation Git tree `4aab753e3401ba18dffced1f8a3e4d743ff1948c`. The parent projects retain their original authorship. The test harness and additional proofs were prepared with OpenAI Codex.

| Hub | Book | Revision | Role |
| --- | --- | --- | --- |
| [4258](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4258) | [#2166](https://github.com/higher-category-formalization/higher-topos-theory/pull/2166) | `a2dda4866746` | Constant-presheaf descent and sheaf edge |
| [4313](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4313) | [#2183](https://github.com/higher-category-formalization/higher-topos-theory/pull/2183) | `82c17531362e` | Pointed compact-open comparison |
| [4323](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4323) | [#2187](https://github.com/higher-category-formalization/higher-topos-theory/pull/2187) | `91772b57c72c` | Cyclic prime-power induction |
| [4304](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4304) | [#2193](https://github.com/higher-category-formalization/higher-topos-theory/pull/2193) | `7ede3c6158a0` | One-point diagonal criterion |
| [4371](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4371) | [#2204](https://github.com/higher-category-formalization/higher-topos-theory/pull/2204) | `5895ca693560` | Detection of equivalences on each orbit |
| [4383](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4383) | [#2211](https://github.com/higher-category-formalization/higher-topos-theory/pull/2211) | `5044b2e00ef4` | Space-valued stalk and reflection |
| [4387](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4387) | [#2209](https://github.com/higher-category-formalization/higher-topos-theory/pull/2209) | `cb49c4e258f9` | Period action and annihilation of pointed classes |
| [4396](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4396) | [#2208](https://github.com/higher-category-formalization/higher-topos-theory/pull/2208) | `a5b8722a3ac0` | Filtered colimit of singular fibers |
| [4406](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4406) | [#2210](https://github.com/higher-category-formalization/higher-topos-theory/pull/2210) | `26c350d2fb96` | Section criterion on filtered colimits |

## Reproduction

Use a clean disposable worktree at the base, with the pinned Lean 4.36.0 toolchain and warm Book dependencies. Keep this directory outside that checkout and set `CHECK` to its absolute path. The local archive includes the library-only patch. For a source-only copy, make the exact Git objects in `providers.json` available in the Book clone first. Use the immutable SHAs even if a pull-request head has moved.

The first command verifies the input and target trees in a temporary Git index and stages the 25 paths in the disposable checkout. The generated root remains uncommitted. Run the following from the disposable checkout.

```sh
python3 -B "$CHECK/stage.py"
python3 -B tools/generate_root.py --write
python3 -B tools/generate_root.py --check
lake --wfail build $(cat "$CHECK/targets.txt") +HigherToposTheory
lake env lean -j2 -DwarningAsError=true tests/AxiomAudit.lean
lake env python3 -B "$CHECK/verify.py"
```

The recorded run built the library targets and generated root in bounded batches and ran the [standalone root audit](root-audit.log). The verification script compiled eleven units with warnings fatal and checked all 30 listed declarations against `propext`, `Classical.choice` and `Quot.sound`. This is a targeted combined check. Full worker builds and the separate ledger rehearsal have their own records.
