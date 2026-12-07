-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CoulombNullity.lean.
-- Adapted from this LOT tree, o060/x0156 at 5f01301, CoulombNullity.lean.
-- Adapted from this LOT tree, o058/x0147 at fa0fbc4, CoulombNullity.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeSpectrum
import Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge

/-! The Hessian of the spatial action on the ordinary Coulomb slice. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombNullity

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
open Submission.Obl.Weinstein__boundedCoulombGauge
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open CoulombAction HessianGradient
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))
  {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)

local notation "A" => operator g (And.left hu) r 1
local notation "S" => onSmooth g scalarBlock
local notation "D" => operator g (And.left (reference_solves g h)) 0 1

/-- The smooth spatial variations whose connection component has zero divergence. -/
def slice : Submodule ℝ (Domain g) := (S).ker ⊓ ((S).comp D).ker

private theorem scalar_zero (v : Domain g) : S v = 0 ↔ ∀ p, (field g v p).2.2 = 0 := by
  constructor
  · intro eqn p
    exact congrArg (fun d => (field g d p).2.2) eqn
  · intro hz
    apply field_injective g
    funext p
    change ((0 : Fin 3 → ℝ),(0 : Spinor),(field g v p).2.2) = (0,0,0)
    rw [hz]

theorem mem_slice (v : Domain g) : v ∈ slice g h ↔ S v = 0 ∧
    ∀ p, g.frame.divergence (fun y => (field g v y).1) p = 0 := by
  change (S v = 0 ∧ S (D v) = 0) ↔ _
  rw [scalar_zero g (D v)]
  simp only [reference_rows]

/-- Smooth scalar generators, realized in the extended test space. -/
def scalarTest {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) : Domain g :=
  ofSmooth g (show ContMDiff I 𝓘(ℝ,Variation) ∞ (scalar f) from
    contMDiff_const.prodMk_space (contMDiff_const.prodMk_space hf))

/-- Every smooth spatial field is the sum of an ordinary Coulomb field and
a true infinitesimal gauge transformation of the same stationary solution. -/
theorem spatial_split (w : Domain g) (hw : S w = 0) :
    ∃ v ∈ slice g h, ∃ z : Domain g, w = v + A (S z) := by
  let b := fun x => (field g w x).1
  have hb := contMDiff_pi_module_iff.mp (formPart.contDiff.contMDiff.comp (field_smooth g w))
  let P := oneFormOfComponents g.frame b hb
  have hp : g.frame.components P = b := components_oneFormOfComponents ..
  obtain ⟨f,hf,hd⟩ := CoulombGauge.coulomb_potential g P
  let z := scalarTest g hf
  let v := w - A (S z)
  refine ⟨v,(mem_slice g h v).mpr ⟨?_,?_⟩,z,(sub_add_cancel w _).symm⟩
  · have hz : S (A (S z)) = 0 := (scalar_zero g _).mpr fun p => by
      rw [GaugeModes.scalar_image g hu]
      rfl
    exact ((S).map_sub _ _).trans (by rw [hw,hz,sub_self])
  · have eqb : (fun y => (field g v y).1) = fun y j => b y j + g.frame.deriv j f y := by
      funext y j
      change (field g w y).1 j - (field g (A (S z)) y).1 j = _
      rw [GaugeModes.scalar_image g hu]
      exact sub_neg_eq_add _ _
    simpa only [eqb,← hp] using hd

private theorem vertical_pair_zero {w : Domain g} (hw : S w = 0) (z : Domain g) :
    ⟪A w,A (S z)⟫ = 0 := by
  rw [operator_symmetric g hu.1 r 1, GaugeModes.scalar_square g hu z,
    ← scalar_symm g w,hw,inner_zero_left]

private theorem row_of_radical {w : Domain g} (hw : S w = 0)
    (null : ∀ v ∈ slice g h, ⟪A w,v⟫ = 0) : S (A w) = A w := by
  have all (x : Domain g) (hx : S x = 0) : ⟪A w,x⟫ = 0 := by
    obtain ⟨v,hv,z,rfl⟩ := spatial_split g h hu x hx
    rw [inner_add_right,null v hv,vertical_pair_zero g h hu hw,add_zero]
  let d := A w - S (A w)
  have sd : S d = 0 := by rw [map_sub,scalar_idem,sub_self]
  have hd : ⟪d,d⟫ = 0 := by
    change ⟪A w - S (A w),d⟫ = 0
    rw [inner_sub_left,all d sd,scalar_symm g (A w) d,sd,inner_zero_right,sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hd)).symm

/-- The entire smooth nullspace of the constrained Hessian consists of full
extended zero modes plus infinitesimal gauge vectors, restricted to the slice. -/
theorem radical_iff (w : Domain g) (hw : w ∈ slice g h) :
    (∀ v ∈ slice g h, ⟪A w,v⟫ = 0) ↔
      ∃ k z : Domain g, A k = 0 ∧ w = k + A (S z) := by
  have hs := operator_symmetric g hu.1 r 1
  have sq := GaugeModes.square_commutes (scalar_symm g) hs (GaugeModes.scalar_square g hu)
  constructor
  · intro null
    have scal := row_of_radical g h hu ((mem_slice g h w).mp hw).1 null
    obtain ⟨z,k,hk,hz⟩ := SmoothFredholm.preimage_mod_kernel g hu.1 r 1 w
    have eqn : A (A z) = A w := by rw [← hz,map_add,hk,add_zero]
    have sqz : A (A (z - S z)) = 0 := by rw [map_sub,map_sub,sq,eqn,scal,sub_self]
    have zero : A (z - S z) = 0 := inner_self_eq_zero.mp (by rw [hs,sqz,inner_zero_right])
    have ez : A z = A (S z) := sub_eq_zero.mp (((A).map_sub ..).symm.trans zero)
    exact ⟨k,z,hk,by rw [← hz,ez,add_comm]⟩
  · rintro ⟨k,z,hk,rfl⟩ v hv
    rw [map_add,hk,zero_add,hs (A (S z)) v]
    exact (real_inner_comm _ _).trans (vertical_pair_zero g h hu ((mem_slice g h v).mp hv).1 z)


/-- The constant phase direction along the residual circle orbit. -/
def phase : Domain g := A (S (scalarTest g (contMDiff_const (c := (1 : ℝ)))))

theorem phase_mem_slice : phase g h hu ∈ slice g h := by
  apply (mem_slice g h _).mpr
  let one := scalarTest g (contMDiff_const (c := (1 : ℝ)))
  have ph : field g (phase g h hu) = gauge g.frame (scaledSpinor r u) (fun _ => 1) :=
    GaugeModes.scalar_image g hu one
  constructor
  · apply (scalar_zero g _).mpr
    intro p
    rw [ph]
    rfl
  · have hb : (fun y => (field g (phase g h hu) y).1) = (0 : M → Fin 3 → ℝ) := by
      funext p j
      rw [ph]
      change -g.frame.deriv j (fun _ => (1:ℝ)) p = 0
      simp [Frame.deriv, mfderiv_const]
      exact neg_zero
    intro p
    rw [hb]
    simp [Frame.divergence,Frame.deriv,mfderiv_const]
    exact Finset.sum_eq_zero (fun _ _ => sub_self (0 : ℝ))

/-- A gauge variation in the ordinary slice has a constant generator. -/
theorem gauge_mem_slice [ConnectedSpace M] (z : Domain g) (hz : A (S z) ∈ slice g h) :
    ∃ t : ℝ, S z = t • S (scalarTest g (contMDiff_const (c := (1 : ℝ)))) := by
  let f := fun p => (field g z p).2.2
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := gaugePart.contDiff.contMDiff.comp (field_smooth g z)
  have eqb : (fun p => (field g (D (S z)) p).1) = fun p => (field g (A (S z)) p).1 := by
    rw [GaugeModes.scalar_image g (reference_solves g h),GaugeModes.scalar_image g hu]
    rfl
  have sc : S (D (D (S z))) = 0 := (scalar_zero g _).mpr fun p => by
    rw [reference_rows g h (D (S z)) p]
    change g.frame.divergence (fun y => (field g (D (S z)) y).1) p = 0
    rw [eqb]
    exact ((mem_slice g h _).mp hz).2 p
  have sq : D (D (S z)) = 0 :=
    (GaugeModes.scalar_square g (reference_solves g h) z).trans sc
  have dz : D (S z) = 0 := inner_self_eq_zero.mp (by
    rw [operator_symmetric g (And.left (reference_solves g h)) 0 1,sq,inner_zero_right])
  have eqgrad := congrArg (field g) dz
  rw [GaugeModes.scalar_image g (reference_solves g h),map_zero] at eqgrad
  have hd (p : M) (j : Fin 3) : g.frame.deriv j f p = 0 :=
    neg_eq_zero.mp (congrArg (fun w : M → Variation => (w p).1 j) eqgrad)
  let p₀ : M := Classical.choice (inferInstance : Nonempty M)
  have hc := locallyConstant_of_frame_deriv_zero c g.frame hf hd
  refine ⟨f p₀,field_injective g (funext fun p => ?_)⟩
  change ((0 : Fin 3 → ℝ),(0 : Spinor),f p) = (f p₀) • ((0 : Fin 3 → ℝ),(0 : Spinor),(1 : ℝ))
  rw [hc.apply_eq_of_preconnectedSpace p p₀]
  simp

/-- At a regular monopole the nullspace on the ordinary Coulomb slice is
precisely the tangent to the constant phase circle. -/
theorem regular_radical [ConnectedSpace M] (reg : inGap g r u 1 0) (w : Domain g) :
    (w ∈ slice g h ∧ ∀ v ∈ slice g h, ⟪A w,v⟫ = 0) ↔ ∃ t : ℝ, w = t • phase g h hu := by
  constructor
  · rintro ⟨hw,hn⟩
    obtain ⟨k,z,hk,eqn⟩ := (radical_iff g h hu w hw).mp hn
    have he := (mem_eigenspace_iff g hu.1 r 1 0 k).mp
      (Module.End.mem_eigenspace_iff.mpr (by simpa only [zero_smul] using hk))
    have hk₀ : k = 0 := field_injective g ((reg _ he).trans (field g).map_zero.symm)
    rw [hk₀,zero_add] at eqn
    obtain ⟨t,ht⟩ := gauge_mem_slice g h hu z (eqn ▸ hw)
    exact ⟨t,eqn.trans (by rw [ht,map_smul]; rfl)⟩
  · rintro ⟨t,rfl⟩
    have hw := (slice g h).smul_mem t (phase_mem_slice g h hu)
    refine ⟨hw,(radical_iff g h hu _ hw).mpr ⟨0,t • scalarTest g (contMDiff_const (c := (1 : ℝ))),map_zero _,?_⟩⟩
    rw [zero_add,map_smul,map_smul]
    rfl

theorem phase_ne_zero (hr : 0 < r) (hirr : ∃ x, u.spinor x ≠ 0) : phase g h hu ≠ 0 := by
  intro hv
  obtain ⟨x,hx⟩ := hirr
  have hΦ : scaledSpinor r u x ≠ 0 :=
    smul_ne_zero (Real.sqrt_pos.mpr (mul_pos (by norm_num) hr)).ne' hx
  have hψ := congrArg (fun d => (field g d x).2.1) hv
  change (field g (A (S (scalarTest g (contMDiff_const (c := (1 : ℝ)))))) x).2.1 = 0 at hψ
  rw [GaugeModes.scalar_image g hu] at hψ
  change (1 : ℝ) • (Complex.I • scaledSpinor r u x) = 0 at hψ
  exact smul_ne_zero Complex.I_ne_zero hΦ ((one_smul ℝ _).symm.trans hψ)

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombNullity
