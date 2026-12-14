import Base455
import Prime11
import Prime17
import Prime19
import Prime23
import Prime29
import Prime31
import Prime37
import Prime41
import Prime43
import Prime47
import Prime53
import Prime59
import Prime61

/-! Putting the prime tests together. -/

namespace NaturalIndices

theorem at11 {n : ℕ} (h : Hit 11 n) : 0<OeisA160324.a n := by
  apply Projective.Prime11.solve
  exact transfer (p:=11) (L:=[2,6,7,8,10]) (by decide +kernel) h

def through11Test : Window 385 := join base (single 11) (by decide)

theorem through11Test_ok : through11Test.proved := join_ok base_ok (single_ok at11)

theorem through11Test_size : through11Test.rest.card=72 := by
  have q : (single 11).rest.card=6 := by decide +kernel
  rw [through11Test,join_card,base_size,q]

theorem at13 {n : ℕ} (h : Hit 13 n) : 0<OeisA160324.a n := by
  apply Projective.Prime13.solve
  exact transfer (p:=13) (L:=[1,3,4,9,10,12]) (by decide +kernel) h

def through13Test : Window 5005 := join through11Test (single 13) (by decide)

theorem through13Test_ok : through13Test.proved := join_ok through11Test_ok (single_ok at13)

theorem through13Test_size : through13Test.rest.card=504 := by
  have q : (single 13).rest.card=7 := by decide +kernel
  rw [through13Test,join_card,through11Test_size,q]

theorem at17 {n : ℕ} (h : Hit 17 n) : 0<OeisA160324.a n := by
  apply Projective.Prime17.solve
  exact transfer (p:=17) (L:=[1,2,4,8,9,13,15,16]) (by decide +kernel) h

def through17Test : Window 85085 := join through13Test (single 17) (by decide)

theorem through17Test_ok : through17Test.proved := join_ok through13Test_ok (single_ok at17)

theorem through17Test_size : through17Test.rest.card=4536 := by
  have q : (single 17).rest.card=9 := by decide +kernel
  rw [through17Test,join_card,through13Test_size,q]

theorem at19 {n : ℕ} (h : Hit 19 n) : 0<OeisA160324.a n := by
  apply Projective.Prime19.solve
  exact transfer (p:=19) (L:=[2,3,8,10,12,13,14,15,18]) (by decide +kernel) h

def through19Test : Window 1616615 := join through17Test (single 19) (by decide)

theorem through19Test_ok : through19Test.proved := join_ok through17Test_ok (single_ok at19)

theorem through19Test_size : through19Test.rest.card=45360 := by
  have q : (single 19).rest.card=10 := by decide +kernel
  rw [through19Test,join_card,through17Test_size,q]

theorem at23 {n : ℕ} (h : Hit 23 n) : 0<OeisA160324.a n := by
  apply Projective.Prime23.solve
  exact transfer (p:=23) (L:=[5,7,10,11,14,15,17,19,20,21,22]) (by decide +kernel) h

def through23Test : Window 37182145 := join through19Test (single 23) (by decide)

theorem through23Test_ok : through23Test.proved := join_ok through19Test_ok (single_ok at23)

theorem through23Test_size : through23Test.rest.card=544320 := by
  have q : (single 23).rest.card=12 := by decide +kernel
  rw [through23Test,join_card,through19Test_size,q]

theorem at29 {n : ℕ} (h : Hit 29 n) : 0<OeisA160324.a n := by
  apply Projective.Prime29.solve
  exact transfer (p:=29) (L:=[1,4,5,6,7,9,13,16,20,22,23,24,25,28]) (by decide +kernel) h

def through29Test : Window 1078282205 := join through23Test (single 29) (by decide)

theorem through29Test_ok : through29Test.proved := join_ok through23Test_ok (single_ok at29)

theorem through29Test_size : through29Test.rest.card=8164800 := by
  have q : (single 29).rest.card=15 := by decide +kernel
  rw [through29Test,join_card,through23Test_size,q]

theorem at31 {n : ℕ} (h : Hit 31 n) : 0<OeisA160324.a n := by
  apply Projective.Prime31.solve
  exact transfer (p:=31) (L:=[3,6,11,12,13,15,17,21,22,23,24,26,27,29,30]) (by decide +kernel) h

def through31Test : Window 33426748355 := join through29Test (single 31) (by decide)

theorem through31Test_ok : through31Test.proved := join_ok through29Test_ok (single_ok at31)

theorem through31Test_size : through31Test.rest.card=130636800 := by
  have q : (single 31).rest.card=16 := by decide +kernel
  rw [through31Test,join_card,through29Test_size,q]

theorem at37 {n : ℕ} (h : Hit 37 n) : 0<OeisA160324.a n := by
  apply Projective.Prime37.solve
  exact transfer (p:=37) (L:=[1,3,4,7,9,10,11,12,16,21,25,26,27,28,30,33,34,36]) (by decide +kernel) h

def through37Test : Window 1236789689135 := join through31Test (single 37) (by decide)

theorem through37Test_ok : through37Test.proved := join_ok through31Test_ok (single_ok at37)

theorem through37Test_size : through37Test.rest.card=2482099200 := by
  have q : (single 37).rest.card=19 := by decide +kernel
  rw [through37Test,join_card,through31Test_size,q]

theorem at41 {n : ℕ} (h : Hit 41 n) : 0<OeisA160324.a n := by
  apply Projective.Prime41.solve
  exact transfer (p:=41) (L:=[1,2,4,5,8,9,10,16,18,20,21,23,25,31,32,33,36,37,39,40]) (by decide +kernel) h

def through41Test : Window 50708377254535 := join through37Test (single 41) (by decide)

theorem through41Test_ok : through41Test.proved := join_ok through37Test_ok (single_ok at41)

theorem through41Test_size : through41Test.rest.card=52124083200 := by
  have q : (single 41).rest.card=21 := by decide +kernel
  rw [through41Test,join_card,through37Test_size,q]

theorem at43 {n : ℕ} (h : Hit 43 n) : 0<OeisA160324.a n := by
  apply Projective.Prime43.solve
  exact transfer (p:=43) (L:=[2,3,5,7,8,12,18,19,20,22,26,27,28,29,30,32,33,34,37,39,42]) (by decide +kernel) h

def through43Test : Window 2180460221945005 := join through41Test (single 43) (by decide)

theorem through43Test_ok : through43Test.proved := join_ok through41Test_ok (single_ok at43)

theorem through43Test_size : through43Test.rest.card=1146729830400 := by
  have q : (single 43).rest.card=22 := by decide +kernel
  rw [through43Test,join_card,through41Test_size,q]

theorem at47 {n : ℕ} (h : Hit 47 n) : 0<OeisA160324.a n := by
  apply Projective.Prime47.solve
  exact transfer (p:=47) (L:=[5,10,11,13,15,19,20,22,23,26,29,30,31,33,35,38,39,40,41,43,44,45,46]) (by decide +kernel) h

def through47Test : Window 102481630431415235 := join through43Test (single 47) (by decide)

theorem through47Test_ok : through47Test.proved := join_ok through43Test_ok (single_ok at47)

theorem through47Test_size : through47Test.rest.card=27521515929600 := by
  have q : (single 47).rest.card=24 := by decide +kernel
  rw [through47Test,join_card,through43Test_size,q]

theorem at53 {n : ℕ} (h : Hit 53 n) : 0<OeisA160324.a n := by
  apply Projective.Prime53.solve
  exact transfer (p:=53) (L:=[1,4,6,7,9,10,11,13,15,16,17,24,25,28,29,36,37,38,40,42,43,44,46,47,49,52]) (by decide +kernel) h

def through53Test : Window 5431526412865007455 := join through47Test (single 53) (by decide)

theorem through53Test_ok : through53Test.proved := join_ok through47Test_ok (single_ok at53)

theorem through53Test_size : through53Test.rest.card=743080930099200 := by
  have q : (single 53).rest.card=27 := by decide +kernel
  rw [through53Test,join_card,through47Test_size,q]

theorem at59 {n : ℕ} (h : Hit 59 n) : 0<OeisA160324.a n := by
  apply Projective.Prime59.solve
  exact transfer (p:=59) (L:=[2,6,8,10,11,13,14,18,23,24,30,31,32,33,34,37,38,39,40,42,43,44,47,50,52,54,55,56,58]) (by decide +kernel) h

def through59Test : Window 320460058359035439845 := join through53Test (single 59) (by decide)

theorem through59Test_ok : through59Test.proved := join_ok through53Test_ok (single_ok at59)

theorem through59Test_size : through59Test.rest.card=22292427902976000 := by
  have q : (single 59).rest.card=30 := by decide +kernel
  rw [through59Test,join_card,through53Test_size,q]

theorem at61 {n : ℕ} (h : Hit 61 n) : 0<OeisA160324.a n := by
  apply Projective.Prime61.solve
  exact transfer (p:=61) (L:=[1,3,4,5,9,12,13,14,15,16,19,20,22,25,27,34,36,39,41,42,45,46,47,48,49,52,56,57,58,60]) (by decide +kernel) h

def through61Test : Window 19548063559901161830545 := join through59Test (single 61) (by decide)

theorem through61Test_ok : through61Test.proved := join_ok through59Test_ok (single_ok at61)

theorem through61Test_size : through61Test.rest.card=691065264992256000 := by
  have q : (single 61).rest.card=31 := by decide +kernel
  rw [through61Test,join_card,through59Test_size,q]

def tested : Window 19548063559901161830545 := through61Test

theorem tested_ok : tested.proved := through61Test_ok

theorem tested_primes : tested.tests=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] := rfl

theorem full_count : (Finset.univ \ tested.rest).card=19547372494636169574545 := by
  rw [size_of,tested,through61Test_size]

theorem full_cover {n : ℕ}
    (h : n≤1000000000 ∨ ∃ p ∈ [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61], Hit p n) : 0<OeisA160324.a n := by
  rcases h with small|test
  · exact initial small
  exact Window.of_hit (A:=tested) tested_ok (by rw [tested_primes];exact test)

theorem full_ordinary {n : ℕ} (h : n≤1000000000 ∨ ∃ p ∈ [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61], Hit p n) : Ordinary n :=
  (counted_iff n).mp (full_cover h)

theorem left_over : (∀ n, 0<OeisA160324.a n) ↔
    ∀ n : ℕ, 1000000000<n → (n:ZMod 19548063559901161830545)∈tested.rest →
      ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
        (|a-b|=1 ∨ |a-b|%4=3) := Window.left_over tested_ok

end NaturalIndices
