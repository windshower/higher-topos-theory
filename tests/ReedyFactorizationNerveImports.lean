module

import HigherToposTheory

open CategoryTheory HigherToposTheory
open ReedyCategory.GoodFiltration

example : List Lean.Name :=
  [``ReedyCategory.GoodFiltration, ``EarlierFactorization, ``normalizeRight,
    ``normalizeRight_right, ``toNormalizeRight, ``fromLeftToNormalizeRight,
    ``isWeaklyContractible_earlierFactorization_iff,
    ``isWeaklyContractible_earlierFactorization_of_endo_eq_id]
