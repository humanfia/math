-- From this LOT tree, o064/x0166 at 150d5db, FixedOrbit.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, FixedOrbit.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.ProjectivePair
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.RealCell

/-! # Real suspension of the finite projective normal pair -/

noncomputable section

namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.ProjectiveCell

open CellHomology RealCell Set Module Topology
open Submission.Lib.ModTwoCompactSupports
open scoped LinearAlgebra.Projectivization

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private abbrev minus (x : E) := ({x} : Set E)ᶜ

omit [NormedSpace ℝ E] in
theorem different_center {A : Set (ℙ ℂ V)} :
    exitSet E (extendPlane A) ⊆ ({((0:E),center V)} : Set (E × (ℙ ℂ (V × ℂ))))ᶜ := by
  rintro x (hx|⟨p,_,he⟩) eqn
  · exact hx (congrArg Prod.fst eqn)
  · exact (includePlane V p).property (he.trans (congrArg Prod.snd eqn))

omit [NormedSpace ℝ E] in
theorem previous_plane (A : Set (ℙ ℂ V)) (k : ℕ) :
    ExactMod ((Subtype.val : ({((0:E),center V)}ᶜ : Set (E × (ℙ ℂ (V × ℂ)))) → _) ⁻¹'
        exitSet E (extendPlane A)) k ↔ ExactMod (exitSet E A) k := by
  rw [punctured_exit E (center V) (center_closed V)]
  have he : (Subtype.val : puncture V → _) ⁻¹' extendPlane A = includePlane V '' A := by
    ext x
    exact ⟨fun ⟨y,hy,eqn⟩ => ⟨y,hy,Subtype.ext eqn⟩,fun ⟨y,hy,eqn⟩ => ⟨y,hy,congrArg Subtype.val eqn⟩⟩
  change ExactMod (exitSet E ((Subtype.val : puncture V → _) ⁻¹' extendPlane A)) k ↔ _
  rw [he]
  have hret : MapsTo (retractPlane V) (includePlane V '' A) A := by
    rintro _ ⟨p,hp,rfl⟩
    rwa [retract_include]
  have hi : (retractPlane V).comp (includePlane V) = ContinuousMap.id _ := ContinuousMap.ext (retract_include V)
  constructor
  · exact exit_retract E (includePlane V) (retractPlane V) (mapsTo_image _ _) hret
      ((ContinuousMap.Homotopy.refl (ContinuousMap.id _)).cast rfl hi.symm) (fun _ _ h => h)
  · apply exit_retract E (retractPlane V) (includePlane V) hret (mapsTo_image _ _) (punctureHomotopy V).symm
    rintro t _ ⟨y,hy,rfl⟩
    change punctureHomotopy V (_,includePlane V y) ∈ _
    rw [punctureHomotopy_plane]
    exact mem_image_of_mem _ hy

variable [FiniteDimensional ℝ E]

theorem relative_product_center (d m k : ℕ) :
    ExactMod ({((0:E),center (Coord d × Coord m))}ᶜ : Set (E × ℙ ℂ ((Coord d × Coord m) × ℂ))) k ↔
      k+1 ≠ finrank ℝ E + 2*(d+m) := by
  let Z := Coord d × Coord m
  let D := finrank ℝ E + 2*(d+m)
  have hd : finrank ℝ (Fin D → ℝ) = finrank ℝ (E × Z) := by
    rw [finrank_fin_fun,finrank_prod,← finrank_mul_finrank ℝ ℂ Z,Complex.finrank_real_complex,
      finrank_prod,finrank_fin_fun,finrank_fin_fun]
  let e := (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  let f : C(Fin D → ℝ,E × ℙ ℂ (Z × ℂ)) := ((ContinuousMap.id E).prodMap (affine Z)).comp ⟨e,e.continuous⟩
  have he : f 0 = ((0:E),center Z) := by change ((e 0).1,affine Z (e 0).2) = _; rw [map_zero]; rfl
  have hclosed : IsClosed ({((0:E),center Z)} : Set (E × ℙ ℂ (Z × ℂ))) := by
    rw [← singleton_prod_singleton]; exact isClosed_singleton.prod (center_closed Z)
  rw [exactMod_iff,compl_compl,← he]
  exact relative_chart D f ((IsOpenEmbedding.id.prodMap (affine_open Z)).comp e.toHomeomorph.isOpenEmbedding)
    (he ▸ hclosed) k

/-- Adding b real negative coordinates shifts each projective local group
up by b, in every positive degree. -/
theorem fixed_orbit_all (d m k : ℕ) :
    ExactMod (exitSet E (axisSet (Coord d) (Coord m))) k ↔
      k+1 < finrank ℝ E + 2*d ∨ finrank ℝ E + 2*(d+m) ≤ k+1 ∨ (k+1)%2 ≠ finrank ℝ E % 2 := by
  induction m generalizing k with
  | zero =>
    have he : exitSet E (axisSet (Coord d) (Coord 0)) = univ := by
      apply eq_univ_of_forall
      intro p
      right
      induction p.2 with | h v hv =>
        exact (mem_axis_iff _ _ v hv).mpr (Subsingleton.elim _ _)
    rw [he]
    exact iff_of_true (exactMod_univ _) (by omega)
  | succ m ih =>
    let Z := Coord d × Coord m
    let A := axisSet (Coord d) (Coord m)
    let B := exitSet E (extendPlane A)
    let P : Set (E × ℙ ℂ (Z × ℂ)) := {((0:E),center Z)}ᶜ
    let e := (Homeomorph.refl E).prodCongr (changeBasis (reassociate d m))
    have he : e ⁻¹' B = exitSet E (axisSet (Coord d) (Coord (m+1))) := by
      ext x
      change (x.1 ≠ 0 ∨ x.2 ∈ (changeBasis (reassociate d m)) ⁻¹' extendPlane (axisSet (Coord d) (Coord m))) ↔ _
      rw [reassociate_set]
      rfl
    rw [exactMod_homeomorph e he]
    have hsub : B ⊆ P := different_center E
    have old (j : ℕ) : ExactMod ((Subtype.val : P → _) ⁻¹' B) j ↔
        j+1 < finrank ℝ E + 2*d ∨ finrank ℝ E + 2*(d+m) ≤ j+1 ∨ (j+1)%2 ≠ finrank ℝ E%2 :=
      (previous_plane E A j).trans (ih j)
    have cell (j : ℕ) : ExactMod P j ↔ j+1 ≠ finrank ℝ E + 2*(d+m) := relative_product_center E d m j
    by_cases ht : k+1 = finrank ℝ E + 2*(d+m)
    · cases k with
      | zero =>
        have hd : d = 0 := by omega
        have hm : m = 0 := by omega
        have : Subsingleton Z := by
          dsimp [Z]; subst d; subst m; infer_instance
        have heq : B = P := Set.Subset.antisymm hsub fun x hx =>
          Or.inl fun hr => hx (Prod.ext hr (eq_center_of_subsingleton Z x.2))
        rw [heq]
        exact iff_of_false (fun h => (cell 0).mp h ht) (by omega)
      | succ k =>
        apply iff_of_false _ (by omega)
        intro h
        exact (cell _).mp (exactMod_quotient hsub h ((old k).mpr (by omega))) ht
    · constructor
      · intro h
        have hold := (old k).mp
        by_contra hbad
        have hx : ExactMod P (k+1) := (cell _).mpr (by omega)
        have hg := hold (exactMod_restrict hsub h hx)
        omega
      · intro h
        exact exactMod_attach hsub ((cell k).mpr ht) ((old k).mpr (by omega))

theorem fixed_orbit (d m k : ℕ) (_hlo : 2 ≤ finrank ℝ E + 2*d) :
    ExactMod (exitSet E (axisSet (Coord d) (Coord m))) k ↔
      k+1 < finrank ℝ E + 2*d ∨ finrank ℝ E + 2*(d+m) ≤ k+1 ∨
        (k+1)%2 ≠ finrank ℝ E % 2 := fixed_orbit_all E d m k

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.ProjectiveCell
