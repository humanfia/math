-- Adapted from this LOT tree, o098/x0232 at d163c87, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/SemistablePicard/SpecializationDegree.lean.
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.CurveEuler
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularSeparation
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.SemistablePicard.SpecializationDegree
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.AbelFiberDegree
open Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__hecke_field_factor_rational_point_height
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open ChartComplex FrameSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
section Pencil
variable {R k K : Type u} [CommRing R] [IsDomain R] [Field k] [Field K] [Algebra R k] [Algebra R K]
    {X Y Z : Scheme.{u}} {f : X ⟶ Spec (.of R)} {q : Y ⟶ Spec (.of k)} {r : Z ⟶ Spec (.of K)}
    {j : Y ⟶ X} {i : Z ⟶ X} (H : IsPullback j q f (baseMap R k)) (G : IsPullback i r f (baseMap R K))
    (P : PencilCover f)
private theorem indices (e : Frames X) :
    (differential (P.baseChange H) (pullFrames j e)).index =
      (differential (P.baseChange G) (pullFrames i e)).index := by
  obtain ⟨b,hb⟩ := EulerIndex.constant (differential P e) (differential_finiteModel P e)
  rw [CurveEuler.baseChange_index H,CurveEuler.baseChange_index G,hb k,hb K]
variable [IsAlgClosed K] [IsIntegral Z] [IsLocallyNoetherian Z] [NoetherianSpace Z]
    [SmoothOfRelativeDimension 1 r]
include H G P
/-- The sign convention for lineClass is the Weil ideal convention. Its
Euler index differs from the trivial index by minus the divisor degree. -/
theorem divisor_degree_zero (L : Picard.Group X) (h : IsOfFinOrder (Picard.pull j L))
    (D : Point Z →₀ ℤ) (hD : lineClass (dvr_curve_point r) (.ofAdd D) = Picard.pull i L) :
    OrderedDivisor.degree D = 0 := by
  obtain ⟨n,hn,hpow⟩ := h.exists_pow_eq_one
  let e := classFrames (L^n)
  let e₀ := classFrames (1 : Picard.Group X)
  have frame (e : Frames X) {A : Scheme.{u}} (a : A ⟶ X) :
      (QuotientGroup.mk (pullFrames a e) : Picard.Group A) = Picard.pull a (QuotientGroup.mk e) := rfl
  have closed : (QuotientGroup.mk (pullFrames j e) : Picard.Group Y) = QuotientGroup.mk (pullFrames j e₀) := by
    rw [frame,frame,classFrames_class,classFrames_class,map_pow,hpow,map_one]
  have eqindex := (indices H G P e).symm.trans ((CurveEuler.congr_frames (P.baseChange H) closed).trans (indices H G P e₀))
  let d := dvr_curve_point r
  let Q := P.baseChange G
  have hnD : lineClass d (.ofAdd (n • D)) = Picard.pull i (L^n) :=
    ((lineClass d).map_pow (.ofAdd D) n).trans ((congrArg (·^n) hD).trans (map_pow (Picard.pull i) L n).symm)
  have hx : weilEuler d (n • D) Q = (differential Q (pullFrames i e)).index := by
    apply CurveEuler.congr_frames Q
    rw [weilFrames_class,frame,classFrames_class]
    exact hnD
  have h₀ : weilEuler d 0 Q = (differential Q (pullFrames i e₀)).index := by
    apply CurveEuler.congr_frames Q
    rw [weilFrames_class,frame,classFrames_class,map_one]
    exact (lineClass d).map_one
  have deg := euler_degree d (n • D) Q
  rw [hx,h₀,map_nsmul,nsmul_eq_mul] at deg
  have ie : (differential Q (pullFrames i e)).index = (differential Q (pullFrames i e₀)).index := eqindex
  rw [ie] at deg
  have z : (n : ℤ) * OrderedDivisor.degree D = 0 := by omega
  exact (mul_eq_zero.mp z).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
end Pencil
variable (p : ℕ) [Fact p.Prime]
variable (K : Type) [Field K] [CharZero K]
local instance smooth : SmoothOfRelativeDimension 1 (fiber p K).hom := by
  obtain ⟨d,hd,hs⟩ := dimension_away p
  exact hs K (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
local instance integral : IsIntegral (fiber p K).left := by
  let v := Spec.algebraMap ℚ K
  have : IsIntegral ((Over.pullback v).obj (fiber p ℚ)).left :=
    pullback_of_geometrically (integral_generic p).geometrically_isIntegral K v
  exact IsIntegral.of_isIso (iterated p v).hom.left
local instance noetherian : AlgebraicGeometry.IsNoetherian (fiber p K).left := by
  have := SmoothOfRelativeDimension.smooth 1 (fiber p K).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (fiber p K).hom
  have := proper_fiber p K
  have := QuasiCompact.compactSpace_of_compactSpace (fiber p K).hom
  exact {}
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.SemistablePicard.SpecializationDegree
