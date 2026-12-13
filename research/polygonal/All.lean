import OddCase
import Seed
import Mixed

/-!
# The full A287616 theorem

Combine the existing seed and mixed-parity results with the certified
all-odd case. The final statement expands the definition of A explicitly.
-/

namespace Polygonal

theorem complete : ∀ n : ℕ, OeisA287616.A n :=
  OMA.R_OeisA287616_conjecture_R1.main OMA.solutionSeed
    (OMA.R_OeisA287616_conjecture_R1_H2_R1.main OMA.solutionMixed OMA.solution)

theorem explicit_sum (n : ℕ) :
    ∃ x y z : ℕ, n = x * (x + 1) / 2 + y * (3 * y + 1) / 2 + z * (5 * z + 1) / 2 :=
  complete n

end Polygonal
