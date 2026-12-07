-- From this LOT tree, o064/x0166 at 150d5db, FreePhysicalSlice.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.PresentationCharts
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.MorseLocalPair
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.SliceHessian

/-! Localizing the finite Borel critical pair at a free phase orbit. -/

noncomputable section

namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FreePhysicalSlice

open Set Topology ProjectiveCell BorelCoordinates PresentationCharts OrbitExcision
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration
open scoped ContDiff

variable {b c N : ℕ} {Y : Type*} [TopologicalSpace Y]

abbrev E (b : ℕ) := Fin b → ℝ
abbrev Cx (c : ℕ) := Fin c → ℂ
abbrev slicePlane (b : ℕ) (l : Cx c →L[ℂ] ℂ) := (BorelLift.sliceForm (E₀ := E b) l).ker
abbrev positive (b : ℕ) (l : Cx c →L[ℂ] ℂ) := BorelLift.positiveSlice (E₀ := E b) l

theorem normalized {x : State b c} (hx : x.2 ≠ 0) : ∃ l : Cx c →L[ℂ] ℂ, l x.2 = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  let l : Cx c →L[ℂ] ℂ := ContinuousLinearMap.proj j
  exact ⟨(x.2 j)⁻¹ • l,inv_mul_cancel₀ hj⟩

def center (l : Cx c →L[ℂ] ℂ) (x : State b c) (hx : l x.2 = 1) : slicePlane b l :=
  ⟨x,by change (l x.2).im = 0; simp [hx]⟩

theorem center_positive (l : Cx c →L[ℂ] ℂ) (x : State b c) (hx : l x.2 = 1) :
    center l x hx ∈ positive b l := by change 0 < (l x.2).re; simp [hx]

theorem orbit_test (l : Cx c →L[ℂ] ℂ) (x : State b c) (hx : l x.2 = 1) (v : positive b l) :
    v.val.val ∈ orbit x ↔ v.val = center l x hx := by
  constructor
  · rintro ⟨z,hz,he⟩
    have hval : l v.val.val.2 = z := by
      rw [← he]
      change l (z • x.2) = z
      rw [map_smul,smul_eq_mul,hx,mul_one]
    have hp := ((BorelLift.linearSlice (E₀ := E b) l).symm v).property.2
    change l v.val.val.2 = (‖l v.val.val.2‖:ℂ) at hp
    rw [hval,hz] at hp
    have hz1 : z = 1 := hp
    rw [hz1] at he
    apply Subtype.ext
    simpa [rotate,center] using he.symm
  · intro he
    exact ⟨1,by simp,by rw [he]; simp [rotate,center]⟩

def chart (B : Presentation b c N Y) (l : Cx c →L[ℂ] ℂ) : C(positive b l × Sphere N,Y) :=
  ⟨fun u => B.project (u.1.val.val,u.2),B.quotient.continuous.comp
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩

private def sliceChart (l : Cx c →L[ℂ] ℂ) :
    (positive b l × Sphere N) ≃ₜ BorelLift.block (Cx N) (BorelLift.off (E := E b) l) :=
  (((BorelLift.linearSlice (E₀ := E b) l).symm).prodCongr (Homeomorph.refl _)).trans
    (BorelLift.freeChart (Cx N) l)

theorem chart_open (B : Presentation b c N Y) (l : Cx c →L[ℂ] ℂ) : IsOpenEmbedding (chart B l) := by
  have ho := BorelLift.project_open (E := E b) (V := Cx c) (W := Cx N) |>.isOpenMap _
    ((BorelLift.off_open (E := E b) l).prod isOpen_univ)
  let e := presentationEquiv (standard b c N) B
  have h := e.isOpenEmbedding.comp (ho.isOpenEmbedding_subtypeVal.comp (sliceChart (b := b) (N := N) l).isOpenEmbedding)
  convert h using 1
  funext u
  exact (equiv_project (standard b c N) B (u.1.val.val,u.2)).symm

theorem local_pair (B : Presentation b c N Y) (f : State b c → ℝ)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ v, f (rotate z v) = f v)
    (x : State b c) (l : Cx c →L[ℂ] ℂ) (hx : l x.2 = 1) (n : ℕ) :
    let U := MorseCongruence.sub (Sphere N) (fun v : slicePlane b l => f v.val) (f x)
    Same (B.criticalSublevel f x) (B.punctured f x) U (U \ MorseCongruence.core (Sphere N) (center l x hx)) (n+1) := by
  let j := chart B l
  let i : C(positive b l × Sphere N,slicePlane b l × Sphere N) :=
    ⟨fun p => (p.1.val,p.2),(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
  let y := center l x hx
  let U := MorseCongruence.sub (Sphere N) (fun v : slicePlane b l => f v.val) (f x)
  let K := MorseCongruence.core (Sphere N) y
  have hi : IsOpenEmbedding i := (BorelLift.positiveSlice_open l).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have cover : B.criticalSublevel f x ∩ B.liftSet (orbit x) ⊆ range j := by
    rintro _ ⟨_,⟨u,hu,rfl⟩⟩
    obtain ⟨z,hz,he⟩ := hu.1
    have hn : z ≠ 0 := norm_pos_iff.mp (hz.trans_gt zero_lt_one)
    let w : Sphere N := ⟨z⁻¹ • u.2.val,by
      change dist _ 0 = 1
      rw [dist_zero_right,norm_smul,norm_inv,hz,inv_one,one_mul]
      exact aux_norm u.2⟩
    refine ⟨(⟨y,center_positive l x hx⟩,w),(B.fiber _ _).mpr ⟨z⁻¹,by rw [norm_inv,hz,inv_one],?_,rfl⟩⟩
    rw [← he]
    exact Prod.ext rfl (inv_smul_smul₀ hn x.2)
  have h₁ := OrbitExcision.restrict j (chart_open B l) (B.criticalSublevel f x) (B.liftSet (orbit x))
    (lift_closed B (orbit_closed x) (orbit_stable x)) cover n
  have h₂ := OrbitExcision.restrict i hi U K (isClosed_eq continuous_fst continuous_const) (by
    rintro ⟨v,w⟩ ⟨_,hv⟩
    exact ⟨(⟨y,center_positive l x hx⟩,w),Prod.ext hv.symm rfl⟩) n
  have hs : j ⁻¹' B.criticalSublevel f x = i ⁻¹' U := by
    ext u
    exact mem_lift B (fun z hz v hv => (inv z hz v).le.trans hv) u.1.val.val u.2
  have hc : j ⁻¹' B.liftSet (orbit x) = i ⁻¹' K := by
    ext u
    exact (mem_lift B (orbit_stable x) u.1.val.val u.2).trans (orbit_test l x hx u.1)
  rw [hs,hc] at h₁
  exact h₁.trans h₂.symm

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FreePhysicalSlice
