-- Adapted from this LOT tree, o064/x0160 at 021555a, RankFixed.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, RankFixed.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.BorelNormal
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.RankTransport

/-! Uniqueness of the nonzero equivariant local class of a fixed orbit. -/

noncomputable section

namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedNormal

open Submission.Obl.Weinstein__stoppedBorelMorseFiltration
open Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration

open CellHomology MorseFiltration RealCell Set Topology Module
open Submission.Lib.ModTwoCompactSupports
open scoped LinearAlgebra.Projectivization

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem rank_origin (d n : ℕ) : RankMod ({0}ᶜ : Set (Fin d → ℝ)) n := by
  by_cases h : n+1 = d
  · subst d
    exact rank_of_classifies (origin_classifies (n+1)).choose_spec
  · apply atMostOne_of_exact ((exactMod_pair _ _).mp _)
    apply exactMod_iff.mpr
    rw [compl_compl]
    exact (relative_origin d n).mpr h

/-- A chart containing a single point with d coordinates has at most two
relative classes over F₂ in each positive degree. -/
theorem rank_chart_point (d : ℕ) (f : C(Fin d → ℝ,X)) (hf : IsOpenEmbedding f)
    (hclosed : IsClosed ({f 0} : Set X)) (n : ℕ) : RankMod ({f 0}ᶜ : Set X) n := by
  have he : f ⁻¹' ({f 0}ᶜ : Set X) = ({0}ᶜ : Set (Fin d → ℝ)) := by
    ext x; exact not_congr (hf.injective.eq_iff)
  apply (rank_excision f hf hclosed.isOpen_compl Subset.rfl (fun x => by
    by_cases h : x = f 0
    · exact Or.inl ⟨0,h.symm⟩
    · exact Or.inr h) n).mpr
  rw [he]
  exact rank_origin d n

omit [NormedSpace ℝ E] in
private theorem rank_exit_retract {A : Set X} {B : Set Y} (p : C(X,Y)) (i : C(Y,X))
    (hp : MapsTo p A B) (hi : MapsTo i B A) (H : (ContinuousMap.id X).Homotopy (i.comp p))
    (hA : ∀ t x, x ∈ A → H (t,x) ∈ A) {n : ℕ} (h : RankMod (exitSet E B) n) :
    RankMod (exitSet E A) n := by
  let f := (ContinuousMap.id E).prodMap p
  let j := (ContinuousMap.id E).prodMap i
  let H' : (ContinuousMap.id _).Homotopy (j.comp f) := {
    toFun z := (z.2.1,H (z.1,z.2.2))
    continuous_toFun := by fun_prop
    map_zero_left x := by simp
    map_one_left x := by ext <;> simp [f,j] }
  exact rank_retract (U := univ) (A := exitSet E A) (V := univ) (B := exitSet E B)
    f j (fun _ _ => trivial) (fun _ hx => hx.imp_right fun hy => hp hy)
    (fun _ _ => trivial) (fun _ hx => hx.imp_right fun hy => hi hy) H'
    (fun _ _ _ => trivial) (fun t _ hx => hx.imp_right (hA t _)) h

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

omit [NormedSpace ℝ E] in
private theorem rank_previous (A : Set (ℙ ℂ V)) {k : ℕ} (h : RankMod (exitSet E A) k) :
    RankMod ((Subtype.val : ({((0:E),ProjectiveCell.center V)}ᶜ : Set (E × (ℙ ℂ (V × ℂ)))) → _) ⁻¹'
      exitSet E (extendPlane A)) k := by
  let U : Set ({((0:E),ProjectiveCell.center V)}ᶜ : Set (E × (ℙ ℂ (V × ℂ)))) := {x | x.val.1 ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const
  apply (rank_excision (offPoint E (ProjectiveCell.center V)) (offPoint_open E _ (center_closed V)) hu
    (fun _ hx => Or.inl hx) (fun x => by
      by_cases hh : x.val.2 = ProjectiveCell.center V
      · exact Or.inr (fun hr => x.property (Prod.ext hr hh))
      · exact Or.inl ⟨(x.val.1,⟨_,hh⟩),Subtype.ext rfl⟩) k).mpr
  have he : (Subtype.val : puncture V → _) ⁻¹' extendPlane A = includePlane V '' A := by
    ext x
    exact ⟨fun ⟨y,hy,h⟩ => ⟨y,hy,Subtype.ext h⟩,
      fun ⟨y,hy,h⟩ => ⟨y,hy,congrArg Subtype.val h⟩⟩
  change RankMod (exitSet E ((Subtype.val : puncture V → _) ⁻¹' extendPlane A)) k
  rw [he]
  apply rank_exit_retract E (retractPlane V) (includePlane V) _ (mapsTo_image _ _) (punctureHomotopy V).symm _ h
  · rintro _ ⟨p,hp,rfl⟩
    rwa [retract_include]
  · rintro t _ ⟨y,hy,rfl⟩
    change punctureHomotopy V (_,includePlane V y) ∈ _
    rw [punctureHomotopy_plane]
    exact mem_image_of_mem _ hy

variable [FiniteDimensional ℝ E]

private theorem rank_product_center (d m k : ℕ) :
    RankMod ({((0:E),ProjectiveCell.center (Coord d × Coord m))}ᶜ : Set (E × ℙ ℂ ((Coord d × Coord m) × ℂ))) k := by
  let Z := Coord d × Coord m
  let D := finrank ℝ E + 2*(d+m)
  have hd : finrank ℝ (Fin D → ℝ) = finrank ℝ (E × Z) := by
    rw [finrank_fin_fun,finrank_prod,← finrank_mul_finrank ℝ ℂ Z,Complex.finrank_real_complex,
      finrank_prod,finrank_fin_fun,finrank_fin_fun]
  let e := (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  let f : C(Fin D → ℝ,E × ℙ ℂ (Z × ℂ)) := ((ContinuousMap.id E).prodMap (affine Z)).comp ⟨e,e.continuous⟩
  have he : f 0 = ((0:E),ProjectiveCell.center Z) := by change ((e 0).1,affine Z (e 0).2) = _; rw [map_zero]; rfl
  have hclosed : IsClosed ({((0:E),ProjectiveCell.center Z)} : Set (E × ℙ ℂ (Z × ℂ))) := by
    rw [← singleton_prod_singleton]; exact isClosed_singleton.prod (center_closed Z)
  rw [← he]
  exact rank_chart_point D f ((IsOpenEmbedding.id.prodMap (affine_open Z)).comp e.toHomeomorph.isOpenEmbedding)
    (he ▸ hclosed) k

theorem fixed_orbit_rank (d m k : ℕ) : RankMod (exitSet E (axisSet (Coord d) (Coord m))) k := by
  induction m with
  | zero =>
    apply atMostOne_of_exact ((exactMod_pair _ _).mp _)
    exact (fixed_orbit_all E d 0 k).mpr (by omega)
  | succ m ih =>
    let Z := Coord d × Coord m
    let A := axisSet (Coord d) (Coord m)
    let B := exitSet E (extendPlane A)
    let P : Set (E × ℙ ℂ (Z × ℂ)) := {((0:E),ProjectiveCell.center Z)}ᶜ
    let e := (Homeomorph.refl E).prodCongr (changeBasis (reassociate d m))
    have he : e ⁻¹' B = exitSet E (axisSet (Coord d) (Coord (m+1))) := by
      ext x
      change (x.1 ≠ 0 ∨ x.2 ∈ (changeBasis (reassociate d m)) ⁻¹' extendPlane (axisSet (Coord d) (Coord m))) ↔ _
      rw [reassociate_set]; rfl
    apply rank_homeomorph e he
    have hsub : B ⊆ P := different_center E
    by_cases ht : k+1 = finrank ℝ E + 2*(d+m)
    · apply rank_add_lower hsub (subset_univ _) _ (rank_product_center E d m k)
      apply (exactPair_iff k).mpr
      apply (previous_plane E A k).mpr
      exact (fixed_orbit_all E d m k).mpr (Or.inr (Or.inl ht.ge))
    · exact rank_add_upper hsub (subset_univ _) ((exactMod_pair P k).mp ((relative_product_center E d m k).mpr ht))
        ((rank_subtype k).mpr (rank_previous E A ih))

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedNormal
