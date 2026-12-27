# Simple connectivity and finite cells of the sphere power attachment

For every natural number `k`, the checked example proves simple connectivity of `WielandPowerAttachment.space k` and exhibits a finite CW structure on that same space with nonempty cells precisely in dimensions 0, 2, and 3. It uses the concrete collar retraction and two-open-set gluing theorem. Determining a nonzero second homotopy class for the prime-power application remains open. [Joint Lean statement](Interaction.lean)

The replay uses Book's Lean 4.36.0 and its existing Mathlib and Shared pins. It compiles the pinned path-cover helper and eight candidate modules directly from their Git blobs, then checks the example with warnings treated as errors. The source and build directories used for these modules are temporary. The log records the completed replay. [Script](replay.py) · [Log](replay.log)

## Run the check

From a built Book checkout at `36c6b0a9c1919b6f95c89b6ee4eea07977246dda` with its pinned dependencies, fetch the candidate objects. These commands leave the checked-out revisions in place.

```sh
git fetch --no-tags https://github.com/windshower/higher-topos-theory.git \
  5d0b9636a3fd05eeca7e652ec6e28791bc36a6d9 \
  34de170ff8ad397afbea06c41c5b6d7b1be97a66 \
  6337b51b466e8322ed1aa1085c5976ca19f792c1 \
  65a8a17680979c07b536f62d6ab483c5b947b377
git -C .lake/packages/lean-formalizations fetch --no-tags \
  https://github.com/windshower/lean-formalizations.git \
  363e7f7b0b52d7128c22b93b1d5aedd327d2d382
```

Keep `Interaction.lean` beside `replay.py`. Set `replay_dir` to that directory and run the following command from the Book checkout.

```sh
lake env python3 "$replay_dir/replay.py" --shared .lake/packages/lean-formalizations
```

## Contributions checked together

| Source | Contribution |
| --- | --- |
| [Book #2335](https://github.com/higher-category-formalization/higher-topos-theory/pull/2335) | Sphere power map, extension criterion and concrete power attachment |
| [Book #2350](https://github.com/higher-category-formalization/higher-topos-theory/pull/2350) and [Book #2365](https://github.com/higher-category-formalization/higher-topos-theory/pull/2365) | Attachment topology and finite CW structure |
| [Hub #4750](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4750) | Collar retraction and path-connected overlap |
| [Hub #4749](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4749) | Two-open-set gluing and simple connectivity of the Euclidean two-sphere |
