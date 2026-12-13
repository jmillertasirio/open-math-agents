import Base455
import Prime17
import Prime19
import Prime23
import Prime29
import Prime31
import Prime37

/-! Putting the prime tests together. -/

namespace NaturalIndices

theorem at13 {n : ℕ} (h : Hit 13 n) : 0<OeisA160324.a n := by
  apply Projective.Prime13.solve
  exact transfer (p:=13) (L:=[1,3,4,9,10,12]) (by decide +kernel) h

def through13Test : Window 455 := join base (single 13) (by decide)

theorem through13Test_ok : through13Test.proved := join_ok base_ok (single_ok at13)

theorem through13Test_size : through13Test.rest.card=84 := by
  have q : (single 13).rest.card=7 := by decide +kernel
  rw [through13Test,join_card,base_size,q]

theorem at17 {n : ℕ} (h : Hit 17 n) : 0<OeisA160324.a n := by
  apply Projective.Prime17.solve
  exact transfer (p:=17) (L:=[1,2,4,8,9,13,15,16]) (by decide +kernel) h

def through17Test : Window 7735 := join through13Test (single 17) (by decide)

theorem through17Test_ok : through17Test.proved := join_ok through13Test_ok (single_ok at17)

theorem through17Test_size : through17Test.rest.card=756 := by
  have q : (single 17).rest.card=9 := by decide +kernel
  rw [through17Test,join_card,through13Test_size,q]

theorem at19 {n : ℕ} (h : Hit 19 n) : 0<OeisA160324.a n := by
  apply Projective.Prime19.solve
  exact transfer (p:=19) (L:=[2,3,8,10,12,13,14,15,18]) (by decide +kernel) h

def through19Test : Window 146965 := join through17Test (single 19) (by decide)

theorem through19Test_ok : through19Test.proved := join_ok through17Test_ok (single_ok at19)

theorem through19Test_size : through19Test.rest.card=7560 := by
  have q : (single 19).rest.card=10 := by decide +kernel
  rw [through19Test,join_card,through17Test_size,q]

theorem at23 {n : ℕ} (h : Hit 23 n) : 0<OeisA160324.a n := by
  apply Projective.Prime23.solve
  exact transfer (p:=23) (L:=[5,7,10,11,14,15,17,19,20,21,22]) (by decide +kernel) h

def through23Test : Window 3380195 := join through19Test (single 23) (by decide)

theorem through23Test_ok : through23Test.proved := join_ok through19Test_ok (single_ok at23)

theorem through23Test_size : through23Test.rest.card=90720 := by
  have q : (single 23).rest.card=12 := by decide +kernel
  rw [through23Test,join_card,through19Test_size,q]

theorem at29 {n : ℕ} (h : Hit 29 n) : 0<OeisA160324.a n := by
  apply Projective.Prime29.solve
  exact transfer (p:=29) (L:=[1,4,5,6,7,9,13,16,20,22,23,24,25,28]) (by decide +kernel) h

def through29Test : Window 98025655 := join through23Test (single 29) (by decide)

theorem through29Test_ok : through29Test.proved := join_ok through23Test_ok (single_ok at29)

theorem through29Test_size : through29Test.rest.card=1360800 := by
  have q : (single 29).rest.card=15 := by decide +kernel
  rw [through29Test,join_card,through23Test_size,q]

theorem at31 {n : ℕ} (h : Hit 31 n) : 0<OeisA160324.a n := by
  apply Projective.Prime31.solve
  exact transfer (p:=31) (L:=[3,6,11,12,13,15,17,21,22,23,24,26,27,29,30]) (by decide +kernel) h

def through31Test : Window 3038795305 := join through29Test (single 31) (by decide)

theorem through31Test_ok : through31Test.proved := join_ok through29Test_ok (single_ok at31)

theorem through31Test_size : through31Test.rest.card=21772800 := by
  have q : (single 31).rest.card=16 := by decide +kernel
  rw [through31Test,join_card,through29Test_size,q]

theorem at37 {n : ℕ} (h : Hit 37 n) : 0<OeisA160324.a n := by
  apply Projective.Prime37.solve
  exact transfer (p:=37) (L:=[1,3,4,7,9,10,11,12,16,21,25,26,27,28,30,33,34,36]) (by decide +kernel) h

def through37Test : Window 112435426285 := join through31Test (single 37) (by decide)

theorem through37Test_ok : through37Test.proved := join_ok through31Test_ok (single_ok at37)

theorem through37Test_size : through37Test.rest.card=413683200 := by
  have q : (single 37).rest.card=19 := by decide +kernel
  rw [through37Test,join_card,through31Test_size,q]

def tested : Window 112435426285 := through37Test

theorem tested_ok : tested.proved := through37Test_ok

theorem tested_primes : tested.tests=[5,7,13,17,19,23,29,31,37] := rfl

theorem full_count : (Finset.univ \ tested.rest).card=112021743085 := by
  rw [size_of,tested,through37Test_size]

theorem full_cover {n : ℕ}
    (h : n≤1000000000 ∨ ∃ p ∈ [5,7,13,17,19,23,29,31,37], Hit p n) : 0<OeisA160324.a n := by
  rcases h with small|test
  · exact initial small
  exact Window.of_hit (A:=tested) tested_ok (by rw [tested_primes];exact test)

theorem full_ordinary {n : ℕ} (h : n≤1000000000 ∨ ∃ p ∈ [5,7,13,17,19,23,29,31,37], Hit p n) : Ordinary n :=
  (counted_iff n).mp (full_cover h)

theorem left_over : (∀ n, 0<OeisA160324.a n) ↔
    ∀ n : ℕ, 1000000000<n → (n:ZMod 112435426285)∈tested.rest →
      ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
        (|a-b|=1 ∨ |a-b|%4=3) := Window.left_over tested_ok

end NaturalIndices
