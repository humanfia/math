import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Polytopes

/-! Calculus for polyhedral graphs. Projection of a fiber product implements
composition, including composition with a map defined only on a collar. -/

namespace Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
open Set
noncomputable section

variable {E F G H : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
  [AddCommGroup G] [Module ℚ G] [AddCommGroup H] [Module ℚ H]

def graphOn (S : Set E) (f : E → F) : Set (E × F) := {z | z.1 ∈ S ∧ z.2 = f z.1}

def PL (S : Set E) (f : E → F) := Poly (graphOn S f)

omit [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F] in
theorem graphOn_eq (S : Set E) (f : E → F) : graphOn S f = (fun x => (x, f x)) '' S := by
  ext ⟨x,y⟩; simp [graphOn, eq_comm]

namespace PL
variable {S T : Set E} {f f' : E → F} {g : E → G}

theorem affine (S : Set E) (hS : Poly S) (A : E →ᵃ[ℚ] F) : PL S A := by
  rw [PL, graphOn_eq]
  exact hS.image ((AffineMap.id ℚ E).prod A)

theorem congr (hf : PL S f) (he : EqOn f f' S) : PL S f' := by
  unfold PL at hf ⊢
  convert hf using 1
  ext ⟨x,y⟩
  exact and_congr_right fun hx => by rw [he hx]

theorem union (hf : PL S f) (ht : PL T f) : PL (S ∪ T) f := by
  simpa only [PL, graphOn_eq, image_union] using Poly.union hf ht

theorem domain (hf : PL S f) : Poly S := by
  have h : Prod.fst '' graphOn S f = S := by simp [graphOn_eq, image_image]
  rw [← h]
  exact (show Poly _ from hf).image AffineMap.fst

theorem post (hf : PL S f) (A : F →ᵃ[ℚ] G) : PL S (fun x => A (f x)) := by
  let B : E × F →ᵃ[ℚ] E × G := AffineMap.fst.prod (A.comp AffineMap.snd)
  have h : B '' graphOn S f = graphOn S (fun x => A (f x)) := by
    rw [graphOn_eq, graphOn_eq, image_image]; rfl
  unfold PL
  exact h ▸ (show Poly _ from hf).image B

theorem pair [FiniteDimensional ℚ E] (hf : PL S f) (hg : PL S g) :
    PL S (fun x => (f x, g x)) := by
  let L : (E × F) × (E × G) →ᵃ[ℚ] E := AffineMap.fst.comp AffineMap.fst
  let R : (E × F) × (E × G) →ᵃ[ℚ] E := AffineMap.fst.comp AffineMap.snd
  let A : (E × F) × (E × G) →ᵃ[ℚ] E × (F × G) := L.prod
    ((AffineMap.snd.comp AffineMap.fst).prod (AffineMap.snd.comp AffineMap.snd))
  have h := (((show Poly _ from hf).prod hg).equalizer L R).image A
  unfold PL
  convert h using 1
  ext ⟨x,y,z⟩
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨((x,f x),(x,g x)), ⟨⟨⟨hx,rfl⟩,⟨hx,rfl⟩⟩,rfl⟩, Prod.ext rfl he.symm⟩
  · rintro ⟨⟨⟨a,b⟩,c,d⟩, ⟨⟨⟨ha,hb⟩,⟨_,hd⟩⟩, hca⟩, he⟩
    change a = c at hca
    change (a,b,d) = (x,y,z) at he
    change b = f a at hb
    change d = g c at hd
    obtain ⟨rfl,rfl,rfl⟩ := (show a = x ∧ b = y ∧ d = z by simpa using he)
    exact ⟨ha,Prod.ext hb (hca ▸ hd)⟩

theorem comp [FiniteDimensional ℚ F] {U : Set F} {k : F → G}
    (hk : PL U k) (hf : PL S f) (hmap : MapsTo f S U) : PL S (fun x => k (f x)) := by
  let L : (E × F) × (F × G) →ᵃ[ℚ] F := AffineMap.snd.comp AffineMap.fst
  let R : (E × F) × (F × G) →ᵃ[ℚ] F := AffineMap.fst.comp AffineMap.snd
  let A : (E × F) × (F × G) →ᵃ[ℚ] E × G :=
    (AffineMap.fst.comp AffineMap.fst).prod (AffineMap.snd.comp AffineMap.snd)
  have h := (((show Poly _ from hf).prod hk).equalizer L R).image A
  unfold PL
  convert h using 1
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨((x,f x),(f x,k (f x))), ⟨⟨⟨hx,rfl⟩,⟨hmap hx,rfl⟩⟩,rfl⟩,Prod.ext rfl hy.symm⟩
  · rintro ⟨⟨⟨a,b⟩,c,d⟩, ⟨⟨⟨ha,hb⟩,⟨_,hd⟩⟩, hca⟩, he⟩
    change b = c at hca
    change (a,d) = (x,y) at he
    change b = f a at hb
    change d = k c at hd
    cases he
    exact ⟨ha,hd.trans (congrArg k (hca.symm.trans hb))⟩

theorem image {S : Set E} {f : E → F} (hf : PL S f) : Poly (f '' S) := by
  have h : Prod.snd '' graphOn S f = f '' S := by rw [graphOn_eq, image_image]
  rw [← h]
  exact (show Poly _ from hf).image AffineMap.snd

/-- A continuous choice across a linear inequality can use both closed halves. -/
theorem branch (A B : E →ᵃ[ℚ] ℚ) (hf : PL S f) (hg : PL S f')
    (hmatch : ∀ x ∈ S, A x = B x → f x = f' x) :
    PL S (fun x => if A x ≤ B x then f x else f' x) := by
  let H := (show Poly _ from hf).cut ((B-A).comp AffineMap.fst)
  let K := (show Poly _ from hg).cut ((A-B).comp AffineMap.fst)
  unfold PL
  convert H.union K using 1
  ext ⟨x,y⟩
  change (x ∈ S ∧ y = (if A x ≤ B x then _ else _)) ↔
    ((x ∈ S ∧ y = f x) ∧ 0 ≤ B x - A x) ∨ ((x ∈ S ∧ y = f' x) ∧ 0 ≤ A x - B x)
  simp only [sub_nonneg]
  by_cases h : A x ≤ B x
  · rw [ite_eq_left h]
    exact ⟨fun p => Or.inl ⟨p,h⟩, fun p => p.elim And.left
      (fun ⟨⟨hx,hy⟩,h'⟩ => ⟨hx,hy.trans (hmatch x hx (h.antisymm h')).symm⟩)⟩
  · simp [h, (le_of_not_ge h)]

theorem minAffine (hS : Poly S) (A B : E →ᵃ[ℚ] ℚ) : PL S (fun x => min (A x) (B x)) := by
  simpa [min_def] using branch A B (affine S hS A) (affine S hS B) (fun _ _ h => h)

end PL
end
end Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
