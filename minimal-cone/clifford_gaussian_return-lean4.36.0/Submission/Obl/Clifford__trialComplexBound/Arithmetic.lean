-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Arithmetic.lean.
import Submission.Obl.Clifford__trialComplexBound.Cleared

/-! ## Absolute upper bounds on the cleared expression -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialComplexBound.ExtensionBound

structure Size where
  q : ℚ

namespace Size
scoped instance : Add Size := ⟨fun a b => ⟨a.q+b.q⟩⟩
scoped instance : Sub Size := ⟨fun a b => ⟨a.q+b.q⟩⟩
scoped instance : Mul Size := ⟨fun a b => ⟨a.q*b.q⟩⟩
scoped instance : SMul ℤ Size := ⟨fun n a => ⟨n.natAbs*a.q⟩⟩

def total : Size :=
  evaluate ⟨1⟩ ⟨5/32⟩ ⟨3/2⟩ ⟨11/10⟩ ⟨11/10⟩ ⟨32⟩ ⟨32000⟩ ⟨32000⟩
    ⟨128000000⟩ ⟨256000000⟩ ⟨128000000⟩ ⟨11/10⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem total_le : total.q ≤ 10^29 := by decide +kernel

end Size

open scoped Size
noncomputable section

structure Enclosure where
  size : Size
  value : ℂ
  bound : ‖value‖ ≤ (size.q : ℝ)

namespace Enclosure

scoped instance : Add Enclosure := ⟨fun a b => ⟨a.size+b.size,a.value+b.value,by
  change _ ≤ ((a.size.q+b.size.q:ℚ):ℝ)
  rw [Rat.cast_add]
  exact (norm_add_le _ _).trans (add_le_add a.bound b.bound)⟩⟩

scoped instance : Sub Enclosure := ⟨fun a b => ⟨a.size-b.size,a.value-b.value,by
  change _ ≤ ((a.size.q+b.size.q:ℚ):ℝ)
  rw [Rat.cast_add]
  exact (norm_sub_le _ _).trans (add_le_add a.bound b.bound)⟩⟩

scoped instance : Mul Enclosure := ⟨fun a b => ⟨a.size*b.size,a.value*b.value,by
  change _ ≤ ((a.size.q*b.size.q:ℚ):ℝ)
  rw [Rat.cast_mul,norm_mul]
  exact mul_le_mul a.bound b.bound (norm_nonneg _) ((norm_nonneg _).trans a.bound)⟩⟩

scoped instance : SMul ℤ Enclosure := ⟨fun n a => ⟨n • a.size,n • a.value,by
  change _ ≤ (((n.natAbs:ℚ)*a.size.q:ℚ):ℝ)
  rw [Rat.cast_mul,Rat.cast_natCast,zsmul_eq_mul,norm_mul,Complex.norm_intCast]
  simpa using mul_le_mul_of_nonneg_left a.bound (Nat.cast_nonneg (α := ℝ) n.natAbs)⟩⟩

end Enclosure

open scoped Enclosure

theorem absolute (s y u a b c d e : ℂ) (hs : ‖s‖ ≤ 11/10) (hy : ‖y‖ ≤ 11/10)
    (hw : ‖1-s‖ ≤ 11/10) (hu : ‖u‖ ≤ 32) (ha : ‖a‖ ≤ 32000) (hb : ‖b‖ ≤ 32000)
    (hc : ‖c‖ ≤ 128000000) (hd : ‖d‖ ≤ 256000000) (he : ‖e‖ ≤ 128000000) :
    ‖evaluate 1 (5/32) (3/2) s y u a b c d e (1-s)‖ ≤ 10^29 := by
  have ht : (Size.total.q:ℝ) ≤ 10^29 := by exact_mod_cast Size.total_le
  apply le_trans _ ht
  exact (evaluate (α := Enclosure)
    ⟨⟨1⟩,1,by norm_num⟩ ⟨⟨5/32⟩,5/32,by norm_num [norm_div]⟩
    ⟨⟨3/2⟩,3/2,by norm_num [norm_div]⟩
    ⟨⟨11/10⟩,s,by simpa using hs⟩ ⟨⟨11/10⟩,y,by simpa using hy⟩
    ⟨⟨32⟩,u,by simpa using hu⟩ ⟨⟨32000⟩,a,by simpa using ha⟩
    ⟨⟨32000⟩,b,by simpa using hb⟩ ⟨⟨128000000⟩,c,by simpa using hc⟩
    ⟨⟨256000000⟩,d,by simpa using hd⟩ ⟨⟨128000000⟩,e,by simpa using he⟩
    ⟨⟨11/10⟩,1-s,by simpa using hw⟩).bound

end
end Submission.Obl.Clifford__trialComplexBound.ExtensionBound
