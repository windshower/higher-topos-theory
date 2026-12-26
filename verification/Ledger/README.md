# Two local checks of the Book ledger

Each patch replaces the same base row in `docs/ledger.csv` at Book `49aa15618acb953ee3f1f2df92f300e5260f7d8f`. Select a single alternative for the corresponding inputs. Keep all other ledger changes from those inputs. A clean application can be tested with `git apply --check` against the base file. A later base or different combination needs separate review.

| Test | Candidate without drafts | Separate experiment with drafts |
|---|---|---|
| Patch | [Without #2166](ledger-without-2166.patch) | [With #2166](ledger-with-2166.patch) |
| PRs | 1844, 2193, 2196, 2204, 2205, 2207, 2208, 2209, 2210, 2211 | 1844, 2193, 2196, 2204, 2207, 2208, 2209, 2210, 2211, 2166, 2183 |
| Source tree before generating the root | `0feed2d05ec7e3feff355c3b0c1d2b0504da27b8` | `c20dc49971acb011d9368e9007067baf6573b946` |
| Combined ledger blob | `70cb5554cb3987543406e5ee2eec86565babda71` | `01a5ca3f7c30460264ea3273c274884d6c39492c` |
| Names in 7.2.2.31 | 19 | 23 |
| Status | planned | planned |
| Default build with warnings fatal | 26,857 jobs passed | 26,865 jobs passed |
| Standalone axiom audit | Passed | Passed |

Both checks used lake-manifest.json blob `cef1960388ca5fd92add382ac8cad112da7e1fa5`. Each also passed the Book checks and 49 tests on an isolated Hub snapshot based on `2c9cf55`. The inputs below identify the exact revisions. For #2166 the experiment applied only the delta from `bc43403cd19af649d796949ebb1c4121d042bc77`. These are contributor checks. No branch here changes the Book pin or proposes integrating the drafts.

| Book PR | Input revision |
|---|---|
| [#1844](https://github.com/higher-category-formalization/higher-topos-theory/pull/1844) | `9a2abecf8f7a3fd8c8887a20b95fced36b172d38` |
| [#2166](https://github.com/higher-category-formalization/higher-topos-theory/pull/2166) | `a2dda486674606a45244b6e3ccd0395ca7488170` |
| [#2183](https://github.com/higher-category-formalization/higher-topos-theory/pull/2183) | `82c17531362e53d2edd098806bfbf6593c5dea1e` |
| [#2193](https://github.com/higher-category-formalization/higher-topos-theory/pull/2193) | `7ede3c6158a0abb5c239cfa7a6e0b78fcda91c74` |
| [#2196](https://github.com/higher-category-formalization/higher-topos-theory/pull/2196) | `75e36ad412f487a8b0d469f51f72f8d1b9df660b` |
| [#2204](https://github.com/higher-category-formalization/higher-topos-theory/pull/2204) | `5895ca693560278ca0f773c84689906c963c88e2` |
| [#2205](https://github.com/higher-category-formalization/higher-topos-theory/pull/2205) | `90cf63671106e580543c1b5dd9fa6a740cfabcd7` |
| [#2207](https://github.com/higher-category-formalization/higher-topos-theory/pull/2207) | `5a80c39653f8c4b03b66e91f58c38bf35c927bdb` |
| [#2208](https://github.com/higher-category-formalization/higher-topos-theory/pull/2208) | `a5b8722a3ac00ac98a312d85af510dcffebb548e` |
| [#2209](https://github.com/higher-category-formalization/higher-topos-theory/pull/2209) | `cb49c4e258f966e78585c28765404c78c802fb41` |
| [#2210](https://github.com/higher-category-formalization/higher-topos-theory/pull/2210) | `26c350d2fb96487cb69f6f13a529d150e349ec47` |
| [#2211](https://github.com/higher-category-formalization/higher-topos-theory/pull/2211) | `5044b2e00ef491682822d177daf8bab8f4042b3f` |
