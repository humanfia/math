-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, ProjectivePair.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, ProjectivePair.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveHomology
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellPairs
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-! # The projective pair for the negative complex normal representation -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell

open CellHomology Module Set Projectivization Topology
open Submission.Lib.ModTwoSingularChains Submission.Lib.ModTwoCompactSupports
open scoped LinearAlgebra.Projectivization

variable (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Projective subspace where all the auxiliary coordinates vanish. -/
def axis : C(ℙ ℂ V, ℙ ℂ (V × W)) :=
  ⟨Projectivization.map (LinearMap.inl ℂ V W) (LinearMap.inl_injective ..),
    Projectivization.continuous_map _ (continuous_id.prodMk continuous_const)⟩

def axisSet := range (axis V W)

theorem axis_mk (x : V) (hx : x ≠ 0) : axis V W (mk ℂ x hx) =
    mk ℂ (x,0) (fun h => hx (congrArg Prod.fst h)) := rfl

theorem mem_axis_iff (x : V × W) (hx : x ≠ 0) : mk ℂ x hx ∈ axisSet V W ↔ x.2 = 0 := by
  constructor
  · rintro ⟨p,h⟩
    induction p with | h v hv =>
      obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ..).mp (h.symm.trans (axis_mk V W v hv))
      simpa using (congrArg Prod.snd hc).symm
  · rcases x with ⟨v,w⟩
    intro h
    change w = 0 at h
    subst w
    exact ⟨mk ℂ v (fun he => hx (Prod.ext he rfl)),rfl⟩

/-- The coordinate inclusion is a topological embedding in every dimension. -/
def axisHomeomorph : (ℙ ℂ V) ≃ₜ axisSet V W := by
  let e : (ℙ ℂ V) ≃ axisSet V W := Equiv.ofInjective _ (Projectivization.map_injective
    (LinearMap.inl ℂ V W) (LinearMap.inl_injective ..))
  refine ⟨e, (axis V W).continuous.subtype_mk _, ?_⟩
  let π := (axisSet V W).restrictPreimage (mk' ℂ)
  let R := (mk' ℂ : _ → ℙ ℂ (V × W)) ⁻¹' axisSet V W
  have hn (r : R) : r.val.val.1 ≠ 0 :=
    fun h => r.val.property (Prod.ext h ((mem_axis_iff V W _ _).mp r.property))
  apply (isOpenQuotientMap_mk'.restrictPreimage (axisSet V W)).isQuotientMap.continuous_iff.mpr
  change Continuous (e.symm ∘ π)
  have he (r : R) : e.symm (π r) = mk ℂ r.val.val.1 (hn r) := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change mk ℂ r.val.val _ = axis V W (mk ℂ _ _)
    rw [axis_mk]
    apply (mk_eq_mk_iff' ..).mpr
    refine ⟨1,?_⟩
    rw [one_smul]
    exact Prod.ext rfl ((mem_axis_iff V W _ _).mp r.property).symm
  simp only [Function.comp_def,he]
  exact Projectivization.continuous_mk
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _

variable {V W}

theorem exact_rank (k : ℕ) [FiniteDimensional ℂ V] :
    Exact (ℙ ℂ V) k ↔ (k+1)%2 = 1 ∨ 2*finrank ℂ V ≤ k+1 := by
  cases hd : finrank ℂ V with
  | zero =>
    have hs : Subsingleton V := Module.finrank_zero_iff.mp hd
    have h : IsEmpty (ℙ ℂ V) := ⟨fun p => p.rep_ne_zero (hs.elim _ _)⟩
    let : IsEmpty (SingularSimplex (ℙ ℂ V) (k+1)) := ⟨fun s => h.false (s (stdVertices (k+1) 0))⟩
    refine iff_of_true (fun z _ => ?_) (Or.inr (by omega))
    rw [Subsingleton.elim z 0]; exact Submodule.zero_mem _
  | succ n =>
    let e := (LinearEquiv.ofFinrankEq V (Fin (n+1) → ℂ) (hd.trans (finrank_fin_fun _).symm)).toContinuousLinearEquiv
    rw [exact_homeomorph (changeBasis e) k,exact_iff]
    omega

def extendPlane (A : Set (ℙ ℂ V)) := (fun x => (includePlane V x).val) '' A

private theorem attach_plane {A : Set (ℙ ℂ V)} {k : ℕ} (ha : ExactMod A k)
    (hp : RelativeVanishes ({center V} : Set (ℙ ℂ (V × ℂ))) k) : ExactMod (extendPlane A) k := by
  apply exactMod_attach (P := puncture V)
  · rintro x ⟨y,_,rfl⟩
    exact (includePlane V y).property
  · apply exactMod_iff.mpr
    rwa [puncture,compl_compl]
  · have he : (Subtype.val : puncture V → _) ⁻¹' extendPlane A = includePlane V '' A := by
      ext x
      exact ⟨fun ⟨y,hy,eqn⟩ => ⟨y,hy,Subtype.ext eqn⟩,fun ⟨y,hy,eqn⟩ => ⟨y,hy,congrArg Subtype.val eqn⟩⟩
    rw [he]
    refine exactMod_of_retract (retractPlane V) (includePlane V) ?_ (mapsTo_image _ _)
      (punctureHomotopy V).symm ?_ ha
    · rintro _ ⟨y,hy,rfl⟩
      rwa [retract_include]
    · rintro t _ ⟨y,hy,rfl⟩
      change punctureHomotopy V (_,includePlane V y) ∈ _
      rw [punctureHomotopy_plane]
      exact mem_image_of_mem _ hy

abbrev Coord (d : ℕ) := Fin d → ℂ

def reassociate (d m : ℕ) : (Coord d × Coord (m+1)) ≃L[ℂ] ((Coord d × Coord m) × ℂ) := by
  have hd : finrank ℂ (Coord (m+1)) = finrank ℂ (Coord m × ℂ) := by
    rw [finrank_prod,finrank_self,finrank_fin_fun,finrank_fin_fun]
  let e := (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  exact ((ContinuousLinearEquiv.refl ℂ (Coord d)).prodCongr e).trans (ContinuousLinearEquiv.prodAssoc ..).symm

private theorem reassociate_axis (d m : ℕ) (x : ℙ ℂ (Coord d)) :
    changeBasis (reassociate d m) (axis (Coord d) (Coord (m+1)) x) =
      (includePlane (Coord d × Coord m) (axis (Coord d) (Coord m) x)).val := by
  induction x with | h v hv =>
    rw [axis_mk,axis_mk,includePlane_mk]
    change mk ℂ (reassociate d m (v,0)) _ = mk ℂ ((v,0),0) _
    apply (mk_eq_mk_iff' ..).mpr
    refine ⟨1,?_⟩
    simp [reassociate]
    rfl

theorem reassociate_set (d m : ℕ) :
    (changeBasis (reassociate d m)) ⁻¹' extendPlane (axisSet (Coord d) (Coord m)) =
      axisSet (Coord d) (Coord (m+1)) := by
  ext x
  constructor
  · rintro ⟨_,⟨p,rfl⟩,he⟩
    exact ⟨p,(changeBasis (reassociate d m)).injective ((reassociate_axis d m p).trans he)⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,⟨p,rfl⟩,(reassociate_axis d m p).symm⟩

private theorem relative_last (d m k : ℕ) :
    RelativeVanishes ({center (Coord d × Coord m)} : Set (ℙ ℂ ((Coord d × Coord m) × ℂ))) k ↔
      k+1 ≠ 2*(d+m) := by
  let Z := Coord d × Coord m
  have hd : finrank ℝ (Fin (2*(d+m)) → ℝ) = finrank ℝ Z := by
    rw [finrank_fin_fun,← finrank_mul_finrank ℝ ℂ Z,Complex.finrank_real_complex,finrank_prod,
      finrank_fin_fun,finrank_fin_fun]
  let e := (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  let f : C(Fin (2*(d+m)) → ℝ,ℙ ℂ (Z × ℂ)) := (affine Z).comp ⟨e,e.continuous⟩
  have he : f 0 = center Z := by change affine Z (e 0) = affine Z 0; rw [map_zero]
  rw [← he]
  exact relative_chart _ f ((affine_open Z).comp e.toHomeomorph.isOpenEmbedding) (he ▸ center_closed Z) k

/-- With d negative complex coordinates and m auxiliary coordinates, the
relative projective pair has nonzero groups at 2d, 2d+2, ..., 2(d+m-1).
This computes its positive-degree groups with the ordinary singular chains. -/
theorem axis_exact_iff (d m k : ℕ) : ExactMod (axisSet (Coord d) (Coord m)) k ↔
    (k+1)%2 = 1 ∨ k+1 < 2*d ∨ 2*(d+m) ≤ k+1 := by
  constructor
  · intro h
    by_contra! hn
    have hin : Exact (ℙ ℂ (Coord d)) k := (exact_rank k).mpr (Or.inr (by rw [finrank_fin_fun]; exact hn.2.1))
    have hout : ¬ Exact (ℙ ℂ (Coord d × Coord m)) k := by
      rw [exact_rank,finrank_prod,finrank_fin_fun,finrank_fin_fun]
      omega
    exact (not_exactMod_of_absolute ((exact_homeomorph (axisHomeomorph _ _) _).mp hin) hout) h
  · induction m with
    | zero =>
      have he : axisSet (Coord d) (Coord 0) = univ := by
        apply eq_univ_of_forall
        intro p
        induction p with | h v hv =>
          exact (mem_axis_iff _ _ v hv).mpr (Subsingleton.elim _ _)
      rw [he]
      exact fun _ => exactMod_univ _
    | succ m ih =>
      intro h
      apply (exactMod_homeomorph (changeBasis (reassociate d m)) (reassociate_set d m) k).mpr
      exact attach_plane (ih (by omega)) ((relative_last d m k).mpr (by omega))

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell
