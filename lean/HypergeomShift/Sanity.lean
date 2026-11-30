/-
Sanity checks of the definitions against the numbers in NOTE.md, Section 2 (N = 22, n = 4):
w_5 = (2380, 3400, 1360, 170, 5) and w_6 = (1820, 3360, 1800, 320, 15) out of C(22, 4) = 7315.
-/
import HypergeomShift.Basic

namespace HypergeomShift

example : (List.range 5).map (W 22 4 5) = [2380, 3400, 1360, 170, 5] := by decide
example : (List.range 5).map (W 22 4 6) = [1820, 3360, 1800, 320, 15] := by decide
example : Nat.choose 22 4 = 7315 := by decide
example : W 22 4 5 5 = 0 := by decide
example : pmf 22 4 5 1 = 3400 / 7315 := by
  have h1 : W 22 4 5 1 = 3400 := by decide
  have h2 : Nat.choose 22 4 = 7315 := by decide
  rw [pmf, h1, h2]; norm_num

end HypergeomShift
