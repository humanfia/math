-- Adapted from: here:o014
import Submission.Lib.PolygonalMoves

open Set AffineMap Filter
open LeanEval.KnotTheory Submission.Lib.PolygonalMoves
open scoped Topology

namespace Submission.Lib.PolygonSubdivision

/-- A set lies in one of the two closed half-spaces of an affine functional. -/
def OnOneSide (L : R3 →ᵃ[ℝ] ℝ) (S : Set R3) : Prop :=
  (∀ x ∈ S, 0 ≤ L x) ∨ (∀ x ∈ S, L x ≤ 0)

theorem OnOneSide.mono {L : R3 →ᵃ[ℝ] ℝ} {S U : Set R3} (h : OnOneSide L U) (hs : S ⊆ U) :
    OnOneSide L S := h.imp (fun H x hx => H x (hs hx)) (fun H x hx => H x (hs hx))

theorem OnOneSide.hull {L : R3 →ᵃ[ℝ] ℝ} {S : Set R3} (h : OnOneSide L S) :
    OnOneSide L (convexHull ℝ S) := by
  rcases h with h | h
  · exact Or.inl (fun _ hx => convexHull_min (t := L ⁻¹' Ici 0) (fun x hx => h x hx)
      ((convex_Ici _).affine_preimage L) hx)
  · exact Or.inr (fun _ hx => convexHull_min (t := L ⁻¹' Iic 0) (fun x hx => h x hx)
      ((convex_Iic _).affine_preimage L) hx)

private noncomputable def tetraBasis (c : Fin 4 → R3) (hi : AffineIndependent ℝ c) :
    AffineBasis (Fin 4) ℝ R3 :=
  ⟨c,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩

private theorem tetra_mem {c : Fin 4 → R3} (hi : AffineIndependent ℝ c) (x : R3) :
    x ∈ convexHull ℝ (range c) ↔ ∀ j, 0 ≤ (tetraBasis c hi).coord j x := by
  change x ∈ convexHull ℝ (range (tetraBasis c hi)) ↔ _
  rw [AffineBasis.convexHull_eq_nonneg_coord]
  rfl

/-- The four face planes of every supporting tetrahedron suffice. A triangle weakly on
one side of each plane has one affine formula, including when it lies on a shared face. -/
theorem finitePL_cutting_planes (f : R3 ≃ₜ R3) (hf : FinitePL f) :
    ∃ D : Finset (R3 →ᵃ[ℝ] ℝ), ∀ a b c : R3, (∀ L ∈ D, OnOneSide L {a,b,c}) →
      ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ {a,b,c}) := by
  classical
  obtain ⟨T,hT,hfix⟩ := hf
  let L (d : T) (j : Fin 4) := (tetraBasis d.val (hT _ d.property).1).coord j
  let D := Finset.univ.image (fun p : T × Fin 4 => L p.1 p.2)
  refine ⟨D,?_⟩
  intro a b c hs
  let S : Set R3 := {a,b,c}
  let o := lineMap (lineMap a b (1/2:ℝ)) c (1/3:ℝ)
  have ho (k : R3 →ᵃ[ℝ] ℝ) : k o = (k a + k b + k c)/3 := by
    dsimp only [o]
    rw [apply_lineMap,apply_lineMap]
    simp only [lineMap_apply_module,smul_eq_mul]
    ring
  have signs (d : T) (j : Fin 4) : OnOneSide (L d j) S :=
    hs _ (Finset.mem_image.mpr ⟨(d,j), Finset.mem_univ _,rfl⟩)
  by_cases H : ∃ d : T, o ∈ convexHull ℝ (range d.val)
  · obtain ⟨d,hd⟩ := H
    obtain ⟨A,hA⟩ := (hT _ d.property).2
    refine ⟨A,hA.mono (convexHull_min ?_ (convex_convexHull ..))⟩
    intro x hx
    apply (tetra_mem (hT _ d.property).1 x).mpr
    intro j
    change 0 ≤ L d j x
    rcases signs d j with h | h
    · exact h x hx
    · have hnon : 0 ≤ L d j o := (tetra_mem (hT _ d.property).1 o).mp hd j
      rw [ho] at hnon
      have ha := h a (by simp [S])
      have hb := h b (by simp [S])
      have hc := h c (by simp [S])
      rcases hx with rfl | rfl | rfl <;> linarith
  · refine ⟨AffineMap.id ℝ R3,?_⟩
    intro x hx
    let γ : ℝ →ᵃ[ℝ] R3 := lineMap x o
    have hstrict (t : ℝ) (ht : t ∈ Ioc 0 1) : f (γ t) = γ t := by
      apply hfix
      intro d hd
      let q : T := ⟨d,hd⟩
      obtain ⟨j,hj⟩ : ∃ j, L q j o < 0 := by
        by_contra! h
        exact H ⟨q,(tetra_mem (hT _ hd).1 o).mpr h⟩
      have hneg : ∀ y ∈ S, L q j y ≤ 0 := by
        rcases signs q j with h | h
        · rw [ho] at hj
          linarith [h a (by simp [S]),h b (by simp [S]),h c (by simp [S])]
        · exact h
      have hxneg := (convexHull_min (t := L q j ⁻¹' Iic 0) (fun y hy => hneg y hy)
        ((convex_Iic _).affine_preimage (L q j)) hx)
      change L q j x ≤ 0 at hxneg
      have htneg : L q j (γ t) < 0 := by
        change L q j (lineMap x o t) < 0
        rw [apply_lineMap,lineMap_apply_module,smul_eq_mul,smul_eq_mul]
        exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hxneg)
          (mul_neg_of_pos_of_neg ht.1 hj)
      exact fun hmem => htneg.not_ge ((tetra_mem (hT _ hd).1 _).mp hmem j)
    have heq : EqOn (f ∘ γ) γ (closure (Ioc 0 1)) :=
      (show EqOn (f ∘ γ) γ (Ioc 0 1) from fun t ht => hstrict t ht).closure
        (f.continuous.comp γ.continuous_of_finiteDimensional) γ.continuous_of_finiteDimensional
    have hzero := heq (show (0:ℝ) ∈ closure (Ioc 0 1) by rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]; simp)
    simpa [γ] using hzero


private theorem edge_zero (L : R3 →ᵃ[ℝ] ℝ) {a b : R3} (ha : L a < 0) (hb : 0 < L b) :
    ∃ x ∈ openSegment ℝ a b, L x = 0 := by
  let p : ℝ →ᵃ[ℝ] ℝ := L.comp (lineMap a b)
  have hz : 0 ∈ Ioo (p 0) (p 1) := by simpa [p] using And.intro ha hb
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo zero_le_one p.continuous_of_finiteDimensional.continuousOn hz
  exact ⟨lineMap a b t,lineMap_mem_openSegment ℝ _ _ ht,he⟩

private theorem plane_induction (C : Set R3 → Prop)
    (cut : ∀ a b c x : R3, x ∈ openSegment ℝ a b →
      C {a,x,c} → C {x,b,c} → C {a,b,c})
    {U : Set R3} (hU : Convex ℝ U) (L : R3 →ᵃ[ℝ] ℝ)
    (side : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, OnOneSide L {a,b,c} → C {a,b,c}) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, C {a,b,c} := by
  have pos {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
      (h₁ : 0 ≤ L a) (h₂ : 0 ≤ L b) (h₃ : 0 ≤ L c) : C {a,b,c} :=
    side a ha b hb c hc <| Or.inl (by rintro x (rfl|rfl|rfl) <;> assumption)
  have neg {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
      (h₁ : L a ≤ 0) (h₂ : L b ≤ 0) (h₃ : L c ≤ 0) : C {a,b,c} :=
    side a ha b hb c hc <| Or.inr (by rintro x (rfl|rfl|rfl) <;> assumption)
  have through {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hn : L a < 0)
      (hp : 0 < L b) (hz : L c = 0) : C {a,b,c} := by
    obtain ⟨x,hx,hx₀⟩ := edge_zero L hn hp
    have hxU := hU.segment_subset ha hb (openSegment_subset_segment ℝ _ _ hx)
    exact cut _ _ _ _ hx (neg ha hxU hc hn.le hx₀.le hz.le) (pos hxU hb hc hx₀.ge hp.le hz.ge)
  have crossing {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hn : L a < 0)
      (hp : 0 < L b) : C {a,b,c} := by
    obtain ⟨x,hx,hx₀⟩ := edge_zero L hn hp
    have hxU := hU.segment_subset ha hb (openSegment_subset_segment ℝ _ _ hx)
    apply cut _ _ _ _ hx
    · by_cases h : L c ≤ 0
      · exact neg ha hxU hc hn.le hx₀.le h
      · simpa only [Set.pair_comm, Set.insert_comm] using through ha hc hxU hn (lt_of_not_ge h) hx₀
    · by_cases h : 0 ≤ L c
      · exact pos hxU hb hc hx₀.ge hp.le h
      · simpa only [Set.pair_comm, Set.insert_comm] using through hc hb hxU (lt_of_not_ge h) hp hx₀
  intro a ha b hb c hc
  by_cases hn : ∀ x ∈ ({a,b,c} : Set R3), 0 ≤ L x
  · exact side a ha b hb c hc (Or.inl hn)
  by_cases hp : ∀ x ∈ ({a,b,c} : Set R3), L x ≤ 0
  · exact side a ha b hb c hc (Or.inr hp)
  push Not at hn hp
  obtain ⟨x,hx,hn⟩ := hn
  obtain ⟨y,hy,hp⟩ := hp
  have perm {a b c x y z : R3}
      (hs : ∀ t, (t = a ∨ t = b ∨ t = c) ↔ (t = x ∨ t = y ∨ t = z))
      (h : C {a,b,c}) : C {x,y,z} := by
    have he : ({a,b,c} : Set R3) = {x,y,z} := Set.ext hs
    rwa [← he]
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  all_goals first
    | exact False.elim (hp.not_ge hn.le)
    | exact perm (by intro; tauto) (crossing ha hb hc hn hp)
    | exact perm (by intro; tauto) (crossing ha hc hb hn hp)
    | exact perm (by intro; tauto) (crossing hb ha hc hn hp)
    | exact perm (by intro; tauto) (crossing hb hc ha hn hp)
    | exact perm (by intro; tauto) (crossing hc ha hb hn hp)
    | exact perm (by intro; tauto) (crossing hc hb ha hn hp)

/-- Prove a property of (unordered) triangles by cutting along the face planes for a
finite PL homeomorphism. Every cut subdivides one edge at a strict interior point and joins
it to the opposite vertex. The only triangles required as base cases have one affine formula
on their entire closed hull. -/
theorem finitePL_triangle_induction (f : R3 ≃ₜ R3) (hf : FinitePL f) (C : Set R3 → Prop)
    (leaf : ∀ a b c : R3, ∀ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ {a,b,c}) → C {a,b,c})
    (cut : ∀ a b c x : R3, x ∈ openSegment ℝ a b → C {a,x,c} → C {x,b,c} → C {a,b,c}) :
    ∀ a b c : R3, C {a,b,c} := by
  classical
  obtain ⟨D,hD⟩ := finitePL_cutting_planes f hf
  have recur (M : Finset (R3 →ᵃ[ℝ] ℝ)) : ∀ a b c : R3,
      (∀ L ∈ D, L ∉ M → OnOneSide L {a,b,c}) → C {a,b,c} := by
    induction M using Finset.induction with
    | empty =>
      intro a b c hs
      obtain ⟨A,hA⟩ := hD a b c (fun l hl => hs l hl (by simp))
      exact leaf _ _ _ A hA
    | insert L M _ ih =>
      intro a b c hs
      let S : Set R3 := {a,b,c}
      have hsub := subset_convexHull ℝ S
      apply plane_induction C cut (convex_convexHull ℝ S) L _ a (hsub (by simp [S]))
        b (hsub (by simp [S])) c (hsub (by simp [S]))
      intro a' ha b' hb c' hc hL
      apply ih
      intro k hk hnot
      by_cases he : k = L
      · simpa [he] using hL
      · have hold := (hs k hk (by simp [he,hnot])).hull
        exact hold.mono (by rintro x (rfl|rfl|rfl) <;> assumption)
  exact fun a b c => recur D a b c (fun _ h hn => (hn h).elim)


/-- Every directed segment subdivides at interior points into subsegments on which a
finite PL homeomorphism has a single affine formula. -/
theorem finitePL_segment_induction (f : R3 ≃ₜ R3) (hf : FinitePL f) (R : R3 → R3 → Prop)
    (leaf : ∀ a b, ∀ A : R3 →ᵃ[ℝ] R3, EqOn f A (segment ℝ a b) → R a b)
    (cut : ∀ a b x, x ∈ openSegment ℝ a b → R a x → R x b → R a b) :
    ∀ a b, R a b := by
  let C (S : Set R3) := ∀ x ∈ S, ∀ y ∈ S, R x y
  have hleaf (a b c : R3) (A : R3 →ᵃ[ℝ] R3) (hA : EqOn f A (convexHull ℝ {a,b,c})) :
      C {a,b,c} := by
    intro x hx y hy
    exact leaf x y A (hA.mono ((convex_convexHull ℝ _).segment_subset (subset_convexHull _ _ hx)
      (subset_convexHull _ _ hy)))
  have hcut (a b c m : R3) (hm : m ∈ openSegment ℝ a b) (h₁ : C {a,m,c}) (h₂ : C {m,b,c}) :
      C {a,b,c} := by
    have hab := cut a b m hm (h₁ _ (by simp) _ (by simp)) (h₂ _ (by simp) _ (by simp))
    have hba := cut b a m (by rwa [openSegment_symm]) (h₂ _ (by simp) _ (by simp)) (h₁ _ (by simp) _ (by simp))
    rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl)
    all_goals first
      | exact hab
      | exact hba
      | (apply h₁ <;> simp <;> done)
      | (apply h₂ <;> simp)
  intro a b
  exact finitePL_triangle_induction f hf C hleaf hcut a b b a (by simp) b (by simp)

end Submission.Lib.PolygonSubdivision
