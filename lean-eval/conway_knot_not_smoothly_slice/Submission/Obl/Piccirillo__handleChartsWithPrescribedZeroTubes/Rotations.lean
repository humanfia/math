import Submission.Obl.Piccirillo__existsZeroFraming.Interpolation

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Function Set Filter Quaternion
open Submission.Obl.Piccirillo__existsZeroFraming
open scoped Topology ContinuousMap unitInterval

noncomputable section

def clip (s : ℝ) : I := projIcc (0 : ℝ) 1 zero_le_one s

theorem clip_cont : Continuous clip := continuous_projIcc (h := zero_le_one)

theorem clip_coe (a : I) : clip a = a := projIcc_val zero_le_one a

/-- Transport imaginary units along compact families of paths. A common
subdivision makes transport identical for members having identical paths. -/
theorem rotor_transport {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (V : C(I × X, ℍ)) (hsq : ∀ z, V z * V z = -1) :
    ∃ P : C(X,ℍ), (∀ x, P x ≠ 0 ∧ P x * V (0,x) = V (1,x) * P x) ∧
      (∀ x y, (∀ t, V (t,x) = V (t,y)) → P x = P y) ∧
      ∀ x, (∀ t, V (t,x) = V (0,x)) → P x = 1 := by
  let next (z : ℝ × (I × X)) := (clip (z.2.1.val + z.1), z.2.2)
  have cnext : Continuous next :=
    (clip_cont.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).add
      continuous_fst)).prodMk (continuous_snd.comp continuous_snd)
  let inc (z : ℝ × (I × X)) := rotor (V z.2) (V (next z))
  have ci : Continuous inc := (continuous_const (y := (1/2:ℝ))).smul ((continuous_const (y := (1:ℍ))).sub
    ((V.continuous.comp cnext).mul (V.continuous.comp continuous_snd)))
  have uniform : ∀ᶠ d in 𝓝 (0:ℝ), ∀ z : I × X, inc (d,z) ≠ 0 := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually (P := fun d (z : I × X) =>
        inc (d,z) ≠ 0) (x₀ := (0:ℝ)) (fun z _ => (ci.continuousAt (x := (0,z))).eventually_ne (y := 0) (by
          simp only [inc,next,add_zero,clip_coe,Prod.mk.eta,rotor_self (hsq z),ne_eq,one_ne_zero,not_false_eq_true]))
    exact h.mono (fun _ h z => h z trivial)
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually uniform).exists
  let s (j : ℕ) := clip ((j:ℝ) / (n+1:ℝ))
  have sval {j : ℕ} (hj : j ≤ n+1) : (s j).val = (j:ℝ) / (n+1:ℝ) :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one (x := (j:ℝ)/(n+1:ℝ))
      (show (j:ℝ)/(n+1:ℝ) ∈ Icc 0 1 from ⟨by positivity,
        (div_le_one (by positivity)).mpr (by exact_mod_cast hj)⟩))
  have nz (j : ℕ) (hj : j ≤ n) (x : X) :
      rotor (V (s j,x)) (V (s (j+1),x)) ≠ 0 := by
    have he : s (j+1) = clip ((s j).val + 1 / (n+1:ℝ)) := by
      rw [sval (by omega : j ≤ n+1)]
      simp [s,add_div]
    simpa only [inc,next,he] using hn (s j,x)
  let P : ℕ → X → ℍ := Nat.rec (fun _ => 1)
    (fun i prev x => rotor (V (s i,x)) (V (s (i+1),x)) * prev x)
  have aux (j : ℕ) (hj : j ≤ n+1) : Continuous (P j) ∧
      (∀ x, P j x ≠ 0 ∧ P j x * V (s 0,x) = V (s j,x) * P j x) ∧
      (∀ x y, (∀ t, V (t,x) = V (t,y)) → P j x = P j y) ∧
      ∀ x, (∀ t, V (t,x) = V (0,x)) → P j x = 1 := by
    induction j with
    | zero => exact ⟨continuous_const, fun _ => ⟨one_ne_zero, by simp [P]⟩, fun _ _ _ => rfl,
        fun _ _ => rfl⟩
    | succ i ih =>
      obtain ⟨c,p,hcon,hconst⟩ := ih (by omega)
      have cs (j : ℕ) : Continuous (fun x : X => V (s j,x)) :=
        V.continuous.comp (continuous_const.prodMk continuous_id)
      refine ⟨((continuous_const (y := (1/2:ℝ))).smul ((continuous_const (y := (1:ℍ))).sub ((cs _).mul (cs _)))).mul c,
        fun x => ⟨mul_ne_zero (nz i (by omega) x) (p x).1, ?_⟩, ?_, ?_⟩
      · change (rotor _ _ * P i x) * _ = _ * (rotor _ _ * P i x)
        rw [mul_assoc,(p x).2,← mul_assoc,rotor_intertwines (hsq _) (hsq _),mul_assoc]
      · intro x y h
        change rotor _ _ * P i x = rotor _ _ * P i y
        rw [hcon _ _ h,h (s i),h (s (i+1))]
      · intro x h
        change rotor _ _ * P i x = 1
        rw [h (s i),h (s (i+1)),rotor_self (hsq _),hconst _ h,one_mul]
  obtain ⟨cp,hp,hcon,hconst⟩ := aux (n+1) le_rfl
  have s0 : s 0 = 0 := Subtype.ext (by simpa using sval (j := 0) (by omega))
  have s1 : s (n+1) = 1 := Subtype.ext (by simpa [show (n:ℝ)+1 ≠ 0 by positivity] using sval (j := n+1) le_rfl)
  rw [s0,s1] at hp
  exact ⟨⟨_,cp⟩,hp,hcon,hconst⟩

end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
