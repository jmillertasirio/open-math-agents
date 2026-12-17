import Grid
namespace DigitPairs

def maxQ : ℕ := 172896201

def checkDigit (n : ℕ) := jump (100*(n%maxQ)/maxQ)

def conflict (x : ℕ) : Bool :=
  2 < (checkDigit x + checkDigit (58106404*x) +
    9*(checkDigit (80004106*x) + checkDigit (150998500*x)) + 1) % 10

def eliminated (x : ℕ) : Bool :=
  (List.range 15).any fun i => conflict (10^i*x)

def block (k : ℕ) : Bool :=
  (List.range 4096).all fun j => eliminated (1 + 487*(4096*k+j))


set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

theorem multiples :
    (List.range 729).all (fun i => eliminated (487 + 487^2*i)) = true := by
  decide +kernel

theorem part0 : block 0 = true := by decide +kernel
theorem part1 : block 1 = true := by decide +kernel
theorem part2 : block 2 = true := by decide +kernel
theorem part3 : block 3 = true := by decide +kernel
theorem part4 : block 4 = true := by decide +kernel
theorem part5 : block 5 = true := by decide +kernel
theorem part6 : block 6 = true := by decide +kernel
theorem part7 : block 7 = true := by decide +kernel
theorem part8 : block 8 = true := by decide +kernel
theorem part9 : block 9 = true := by decide +kernel
theorem part10 : block 10 = true := by decide +kernel
theorem part11 : block 11 = true := by decide +kernel
theorem part12 : block 12 = true := by decide +kernel
theorem part13 : block 13 = true := by decide +kernel
theorem part14 : block 14 = true := by decide +kernel
theorem part15 : block 15 = true := by decide +kernel
theorem part16 : block 16 = true := by decide +kernel
theorem part17 : block 17 = true := by decide +kernel
theorem part18 : block 18 = true := by decide +kernel
theorem part19 : block 19 = true := by decide +kernel
theorem part20 : block 20 = true := by decide +kernel
theorem part21 : block 21 = true := by decide +kernel
theorem part22 : block 22 = true := by decide +kernel
theorem part23 : block 23 = true := by decide +kernel
theorem part24 : block 24 = true := by decide +kernel
theorem part25 : block 25 = true := by decide +kernel
theorem part26 : block 26 = true := by decide +kernel
theorem part27 : block 27 = true := by decide +kernel
theorem part28 : block 28 = true := by decide +kernel
theorem part29 : block 29 = true := by decide +kernel
theorem part30 : block 30 = true := by decide +kernel
theorem part31 : block 31 = true := by decide +kernel
theorem part32 : block 32 = true := by decide +kernel
theorem part33 : block 33 = true := by decide +kernel
theorem part34 : block 34 = true := by decide +kernel
theorem part35 : block 35 = true := by decide +kernel
theorem part36 : block 36 = true := by decide +kernel
theorem part37 : block 37 = true := by decide +kernel
theorem part38 : block 38 = true := by decide +kernel
theorem part39 : block 39 = true := by decide +kernel
theorem part40 : block 40 = true := by decide +kernel
theorem part41 : block 41 = true := by decide +kernel
theorem part42 : block 42 = true := by decide +kernel
theorem part43 : block 43 = true := by decide +kernel
theorem part44 : block 44 = true := by decide +kernel
theorem part45 : block 45 = true := by decide +kernel
theorem part46 : block 46 = true := by decide +kernel
theorem part47 : block 47 = true := by decide +kernel
theorem part48 : block 48 = true := by decide +kernel
theorem part49 : block 49 = true := by decide +kernel
theorem part50 : block 50 = true := by decide +kernel
theorem part51 : block 51 = true := by decide +kernel
theorem part52 : block 52 = true := by decide +kernel
theorem part53 : block 53 = true := by decide +kernel
theorem part54 : block 54 = true := by decide +kernel
theorem part55 : block 55 = true := by decide +kernel
theorem part56 : block 56 = true := by decide +kernel
theorem part57 : block 57 = true := by decide +kernel
theorem part58 : block 58 = true := by decide +kernel
theorem part59 : block 59 = true := by decide +kernel
theorem part60 : block 60 = true := by decide +kernel
theorem part61 : block 61 = true := by decide +kernel
theorem part62 : block 62 = true := by decide +kernel
theorem part63 : block 63 = true := by decide +kernel
theorem part64 : block 64 = true := by decide +kernel
theorem part65 : block 65 = true := by decide +kernel
theorem part66 : block 66 = true := by decide +kernel
theorem part67 : block 67 = true := by decide +kernel
theorem part68 : block 68 = true := by decide +kernel
theorem part69 : block 69 = true := by decide +kernel
theorem part70 : block 70 = true := by decide +kernel
theorem part71 : block 71 = true := by decide +kernel
theorem part72 : block 72 = true := by decide +kernel
theorem part73 : block 73 = true := by decide +kernel
theorem part74 : block 74 = true := by decide +kernel
theorem part75 : block 75 = true := by decide +kernel
theorem part76 : block 76 = true := by decide +kernel
theorem part77 : block 77 = true := by decide +kernel
theorem part78 : block 78 = true := by decide +kernel
theorem part79 : block 79 = true := by decide +kernel
theorem part80 : block 80 = true := by decide +kernel
theorem part81 : block 81 = true := by decide +kernel
theorem part82 : block 82 = true := by decide +kernel
theorem part83 : block 83 = true := by decide +kernel
theorem part84 : block 84 = true := by decide +kernel
theorem part85 : block 85 = true := by decide +kernel
theorem part86 : block 86 = true := by decide +kernel

theorem census (k : ℕ) (hk : k < 87) : block k = true := by
  interval_cases k
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22
  · exact part23
  · exact part24
  · exact part25
  · exact part26
  · exact part27
  · exact part28
  · exact part29
  · exact part30
  · exact part31
  · exact part32
  · exact part33
  · exact part34
  · exact part35
  · exact part36
  · exact part37
  · exact part38
  · exact part39
  · exact part40
  · exact part41
  · exact part42
  · exact part43
  · exact part44
  · exact part45
  · exact part46
  · exact part47
  · exact part48
  · exact part49
  · exact part50
  · exact part51
  · exact part52
  · exact part53
  · exact part54
  · exact part55
  · exact part56
  · exact part57
  · exact part58
  · exact part59
  · exact part60
  · exact part61
  · exact part62
  · exact part63
  · exact part64
  · exact part65
  · exact part66
  · exact part67
  · exact part68
  · exact part69
  · exact part70
  · exact part71
  · exact part72
  · exact part73
  · exact part74
  · exact part75
  · exact part76
  · exact part77
  · exact part78
  · exact part79
  · exact part80
  · exact part81
  · exact part82
  · exact part83
  · exact part84
  · exact part85
  · exact part86

end DigitPairs
