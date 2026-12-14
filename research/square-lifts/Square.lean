import TableEight
import TableSix
import Polygonal

/-!
# Square divisors of the shifted targets

Neither result imposes an upper bound on n. In both, a is allowed to
be composite and the cofactor can have arbitrary common factors with a.
-/

namespace Lifts

theorem sun_767 {a n : ℕ} (lo : a=11 ∨ 17≤a) (hi : a≤1000)
    (h : a^2 ∣ 40*n+23) : OeisA255916.IsSumOfGmPjPk 7 n 6 7 :=
  Six.convert (Six.criterion Six.tests Six.coverage lo hi h)

theorem sun_789 {a n : ℕ} (lo : 29≤a) (hi : a≤1000)
    (h : a^2 ∣ 210*n+211) : OeisA255916.IsSumOfGmPjPk 7 n 8 9 :=
  Eight.convert (Eight.criterion Eight.tests Eight.coverage lo hi h)

theorem count_789 {a n : ℕ} (lo : 29≤a) (hi : a≤1000)
    (h : a^2 ∣ 210*n+211) : 0 < OeisA255916.a n :=
  positive (sun_789 lo hi h)

end Lifts
