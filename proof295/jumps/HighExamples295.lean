import jumps.High295

/-! High-period boundary checks with the actual fixed-point constants. -/
namespace Check295
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private def need01 : Int := 5*M-(4*M-3*P)
private def need12 : Int := 5*M-(3*M-3*P)

-- The second pair start meets the guard exactly. There is room for only
-- one complete period before the negative drift takes effect.
example : high 0 ⟨1,need01,2⟩ 10 =
    (3,⟨1,need01+(12*M-9*P),1⟩) := by decide
example : high 0 ⟨1,need01-1,2⟩ 10 = (0,⟨1,need01-1,2⟩) := by decide
example : high 0 ⟨1,need01,2⟩ 2 = (0,⟨1,need01,2⟩) := by decide

-- The final permitted period starts at the threshold.
example : high 1 ⟨2,need12-5*(6*M-6*P),2⟩ 25 =
    (12,⟨2,need12+(6*M-6*P),1⟩) := by decide

-- A positive drift can spend the whole budget, however large.
example : high 1 ⟨4,5*M,0⟩ H =
    (H,⟨4,5*M+(H:Int)*(6*M-3*P),2⟩) := by decide

-- Complete-period dispatch intentionally leaves transient states alone.
example : high 0 ⟨0,7*M,0⟩ H = (0,⟨0,7*M,0⟩) := by decide
end Check295
