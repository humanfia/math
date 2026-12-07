import Submission.Lib.KirbyPictures

/-! Generic rational cone points for a finite set of vertices. -/

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice

open Set Submission.Lib.KirbyBands

/-- On a rational line meeting the complement of a flat, at most one parameter is bad. -/
private theorem finite_bad_parameters (D : AffineSubspace ℚ Point) (x y : Point)
    (h : ∃ t : ℚ, AffineMap.lineMap x y t ∉ D) :
    {t : ℚ | AffineMap.lineMap x y t ∈ D}.Finite := by
  obtain ⟨t, ht⟩ := h
  apply Set.Subsingleton.finite
  intro a ha b hb
  by_contra hab
  let r := (t - a) / (b - a)
  have H := AffineMap.lineMap_mem (Q := D) r ha hb
  apply ht
  have e : (1-r)*a + r*b = t := by
    dsimp [r]
    field_simp [sub_ne_zero.mpr (Ne.symm hab)]
    ring
  have comp := (AffineMap.lineMap x y : ℚ →ᵃ[ℚ] Point).apply_lineMap a b r
  rw [← comp, show AffineMap.lineMap a b r = t by simpa [AffineMap.lineMap_apply_module] using e] at H
  exact H

/-- A finite collection of proper affine subspaces leaves a rational point free. -/
theorem exists_avoid_flats (F : Finset (AffineSubspace ℚ Point)) (hF : ∀ D ∈ F, D ≠ ⊤) :
    ∃ o : Point, ∀ D ∈ F, o ∉ D := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert D F _ ih =>
    obtain ⟨x,hx⟩ := ih (fun E hE => hF E (Finset.mem_insert_of_mem hE))
    obtain ⟨y,hy⟩ : ∃ y : Point, y ∉ D := by
      by_contra! h
      exact hF D (Finset.mem_insert_self ..) (eq_top_iff.mpr fun z _ => h z)
    let bad (E : AffineSubspace ℚ Point) := {t : ℚ | AffineMap.lineMap x y t ∈ E}
    have hb : (⋃ E ∈ insert D F, bad E).Finite := by
      apply (insert D F).finite_toSet.biUnion
      intro E hE
      apply finite_bad_parameters
      rcases Finset.mem_insert.mp hE with rfl | h
      · exact ⟨1, by simpa using hy⟩
      · exact ⟨0, by simpa using hx E h⟩
    obtain ⟨t,ht⟩ := hb.exists_notMem
    exact ⟨AffineMap.lineMap x y t, fun E hE h => ht (mem_iUnion₂.mpr ⟨E,hE,h⟩)⟩

/-- A cone apex avoids every proper affine flat spanned by a subset of the given vertices. -/
def Generic (V : Finset Point) (o : Point) : Prop :=
  ∀ S : Finset Point, S ⊆ V → o ∈ affineSpan ℚ (S : Set Point) → affineSpan ℚ (S : Set Point) = ⊤

theorem exists_generic (V : Finset Point) : ∃ o, Generic V o := by
  classical
  let span (S : Finset Point) := affineSpan ℚ (S : Set Point)
  let F := (V.powerset.image span).erase ⊤
  obtain ⟨o,ho⟩ := exists_avoid_flats F (fun _ h => (Finset.mem_erase.mp h).1)
  refine ⟨o, fun S hS hmem => ?_⟩
  by_contra hp
  exact ho (span S) (Finset.mem_erase.mpr ⟨hp,Finset.mem_image.mpr
    ⟨S,Finset.mem_powerset.mpr hS,rfl⟩⟩) hmem

theorem Generic.mono {V W : Finset Point} {o : Point} (h : Generic W o) (hVW : V ⊆ W) :
    Generic V o := fun S hS => h S (hS.trans hVW)

/-- Any three input vertices span a proper flat in three-space, even if they are collinear. -/
theorem Generic.avoid_three {V : Finset Point} {o a b c : Point} (h : Generic V o)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) :
    o ∉ affineSpan ℚ ({a,b,c} : Set Point) := by
  let T : Finset Point := {a,b,c}
  have ht : T ⊆ V := by simpa [T, Finset.insert_subset_iff] using And.intro ha (And.intro hb hc)
  have he : (T : Set Point) = {a,b,c} := by simp [T]
  intro ho
  have H := h T ht (he ▸ ho)
  rw [he] at H
  have N : affineSpan ℚ (range ![a,b,c]) ≠ ⊤ :=
    affineSpan_range_ne_top_of_card_le_finrank ℚ (by simp) _
  apply N
  rwa [show range ![a,b,c] = {a,b,c} by ext; simp [or_comm,or_left_comm]]

theorem Generic.face_independent {V : Finset Point} {o a b : Point} (h : Generic V o)
    (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b) : AffineIndependent ℚ ![o,a,b] := by
  apply affineIndependent_of_ne_of_notMem_of_mem_of_mem hne (h.avoid_three ha hb hb)
  · exact mem_affineSpan ℚ (by simp)
  · exact mem_affineSpan ℚ (by simp)

end Submission.Obl.Piccirillo__pantsOfLongitudeSplice
