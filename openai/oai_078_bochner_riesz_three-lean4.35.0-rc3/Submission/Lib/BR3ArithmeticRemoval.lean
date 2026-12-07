import Mathlib
import Submission.Lib.BR3ABCEnergy

/-!
Finite arithmetic removal, popular sumsets and bounded translate selection.
Adapted from: here:o119
-/

namespace Submission.Lib.BR3ArithmeticRemoval

open scoped BigOperators
open SimpleGraph.TripartiteFromTriangles
open Sum3

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Arithmetic triangles with differences in three specified sets. -/
def indices (A B C : Finset G) : Finset (G × G × G) :=
  Finset.univ.filter (fun p => p.2.1-p.1 ∈ A ∧ p.2.2-p.2.1 ∈ B ∧ p.2.2-p.1 ∈ C)

theorem mem_indices (A B C : Finset G) (x y z : G) :
    (x,y,z) ∈ indices A B C ↔ y-x ∈ A ∧ z-y ∈ B ∧ z-x ∈ C := by
  simp only [indices, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every solution has one arithmetic triangle for each translation. -/
theorem indices_card (A B C : Finset G) :
    (indices A B C).card = Fintype.card G *
      ((A.product B).filter (fun p => p.1+p.2 ∈ C)).card := by
  classical
  rw [← Finset.card_univ, ← Finset.card_product]
  apply Finset.card_bij (fun p _ => (p.1,(p.2.1-p.1,p.2.2-p.2.1)))
  · intro p hp
    obtain ⟨hA,hB,hC⟩ := (mem_indices A B C p.1 p.2.1 p.2.2).mp hp
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hA,hB⟩,?_⟩⟩
    have hid : (p.2.1-p.1)+(p.2.2-p.2.1) = p.2.2-p.1 := by abel
    rw [hid]
    exact hC
  · intro p hp q hq hpq
    have hx := congrArg (fun z : G × (G × G) => z.1) hpq
    have ha := congrArg (fun z : G × (G × G) => z.2.1) hpq
    have hb := congrArg (fun z : G × (G × G) => z.2.2) hpq
    dsimp only at hx ha hb
    apply Prod.ext hx
    apply Prod.ext <;> apply sub_left_injective
    · simpa only [hx] using ha
    · have hy : p.2.1 = q.2.1 := by exact sub_left_injective (by simpa only [hx] using ha)
      simpa only [hy] using hb
  · intro p hp
    obtain ⟨hp0,hpAB⟩ := Finset.mem_product.mp hp
    obtain ⟨hpAB,hpC⟩ := Finset.mem_filter.mp hpAB
    obtain ⟨hpA,hpB⟩ := Finset.mem_product.mp hpAB
    refine ⟨(p.1,p.1+p.2.1,p.1+p.2.1+p.2.2),?_,?_⟩
    · rw [mem_indices]
      have h1 : p.1+p.2.1-p.1 = p.2.1 := by abel
      have h2 : p.1+p.2.1+p.2.2-(p.1+p.2.1) = p.2.2 := by abel
      have h3 : p.1+p.2.1+p.2.2-p.1 = p.2.1+p.2.2 := by abel
      simpa only [h1,h2,h3] using And.intro hpA (And.intro hpB hpC)
    · apply Prod.ext
      · rfl
      · apply Prod.ext <;> dsimp only <;> abel

/-- Every triangle of the associated graph comes from arithmetic differences. -/
theorem graph_triangles_subset (A B C : Finset G) :
    (graph (indices A B C)).cliqueFinset 3 ⊆
      (indices A B C).image (toTriangle : G × G × G ↪ Finset (G ⊕ G ⊕ G)) := by
  intro s hs
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp
    (SimpleGraph.mem_cliqueFinset_iff.mp hs)
  obtain ⟨a,b,c,heq,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
  obtain ⟨c',hc'⟩ := Graph.in₀₁_iff.mp hab
  obtain ⟨b',hb'⟩ := Graph.in₀₂_iff.mp hac
  obtain ⟨a',ha'⟩ := Graph.in₁₂_iff.mp hbc
  have hA := ((mem_indices A B C a b c').mp hc').1
  have hB := ((mem_indices A B C a' b c).mp ha').2.1
  have hC := ((mem_indices A B C a b' c).mp hb').2.2
  refine Finset.mem_image.mpr ⟨(a,b,c),(mem_indices A B C a b c).mpr ⟨hA,hB,hC⟩,?_⟩
  exact heq

/-- The number of graph triangles is bounded by the solution count times the group size. -/
theorem graph_triangles_card_le (A B C : Finset G) :
    ((graph (indices A B C)).cliqueFinset 3).card ≤ Fintype.card G *
      ((A.product B).filter (fun p => p.1+p.2 ∈ C)).card := by
  calc
    _ ≤ ((indices A B C).image toTriangle).card :=
      Finset.card_le_card (graph_triangles_subset A B C)
    _ ≤ (indices A B C).card := Finset.card_image_le
    _ = _ := indices_card A B C

end Submission.Lib.BR3ArithmeticRemoval

namespace Submission.Lib.BR3ArithmeticRemoval

open scoped BigOperators
open Sum3

/-- For injectively labelled edges, popular labels use at least their threshold
number of distinct removed edges. -/
theorem popular_labels_bound {I J E : Type*} [Fintype J] [DecidableEq E]
    (P : Finset I) (e : I × J → E) (he : Function.Injective e)
    (D : Finset E) (q : ℝ)
    (hpopular : ∀ i ∈ P, q ≤ ((Finset.univ.filter (fun j : J => e (i,j) ∈ D)).card : ℝ)) :
    q*P.card ≤ D.card := by
  classical
  let T := P.sigma (fun i => Finset.univ.filter (fun j : J => e (i,j) ∈ D))
  have hT : T.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun p : Sigma (fun _i : I => J) => e (p.1,p.2))
    · intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    · intro p hp r hr hpr
      have hpair := he hpr
      exact Sigma.ext (congrArg Prod.fst hpair) (heq_of_eq (congrArg Prod.snd hpair))
  have hsum : (∑ i ∈ P,
      ((Finset.univ.filter (fun j : J => e (i,j) ∈ D)).card : ℝ)) ≤ D.card := by
    simpa only [T, Finset.card_sigma, Nat.cast_sum] using (Nat.cast_le.mpr hT :
      (T.card : ℝ) ≤ D.card)
  calc
    _ = ∑ _i ∈ P, q := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum hpopular
    _ ≤ _ := hsum

variable {G : Type*} [AddCommGroup G]

/-- An edge of the first arithmetic difference family, indexed by its label and root. -/
def edge01 (p : G × G) : Sym2 (G ⊕ G ⊕ G) :=
  s(in₀ p.2,in₁ (p.2+p.1))

/-- An edge of the second arithmetic difference family. -/
def edge12 (p : G × G) : Sym2 (G ⊕ G ⊕ G) :=
  s(in₁ p.2,in₂ (p.2+p.1))

/-- An edge of the total-difference family. -/
def edge02 (p : G × G) : Sym2 (G ⊕ G ⊕ G) :=
  s(in₀ p.2,in₂ (p.2+p.1))

theorem edge01_injective : Function.Injective (edge01 : G × G → _) := by
  intro p q hpq
  have h : p.2=q.2 ∧ p.2+p.1=q.2+q.1 := by
    simpa [edge01,Sym2.eq_iff,Sum3.in₀,Sum3.in₁] using hpq
  apply Prod.ext
  · exact add_left_cancel (by simpa only [h.1] using h.2)
  · exact h.1

theorem edge12_injective : Function.Injective (edge12 : G × G → _) := by
  intro p q hpq
  have h : p.2=q.2 ∧ p.2+p.1=q.2+q.1 := by
    simpa [edge12,Sym2.eq_iff,Sum3.in₁,Sum3.in₂] using hpq
  apply Prod.ext
  · exact add_left_cancel (by simpa only [h.1] using h.2)
  · exact h.1

theorem edge02_injective : Function.Injective (edge02 : G × G → _) := by
  intro p q hpq
  have h : p.2=q.2 ∧ p.2+p.1=q.2+q.1 := by
    simpa [edge02,Sym2.eq_iff,Sum3.in₀,Sum3.in₂] using hpq
  apply Prod.ext
  · exact add_left_cancel (by simpa only [h.1] using h.2)
  · exact h.1

end Submission.Lib.BR3ArithmeticRemoval

namespace Submission.Lib.BR3ArithmeticRemoval

open SimpleGraph.TripartiteFromTriangles
open Sum3

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Roots whose edge of a given arithmetic label was deleted. -/
def removedRoots (e : G × G → Sym2 (G ⊕ G ⊕ G)) (D : Finset (Sym2 (G ⊕ G ⊕ G)))
    (a : G) : Finset G := Finset.univ.filter (fun x => e (a,x) ∈ D)

theorem translated_index_mem (A B C : Finset G) {a b : G}
    (ha : a ∈ A) (hb : b ∈ B) (hc : a+b ∈ C) (x : G) :
    (x,x+a,x+a+b) ∈ indices A B C := by
  rw [mem_indices]
  have h1 : x+a-x = a := by abel
  have h2 : x+a+b-(x+a) = b := by abel
  have h3 : x+a+b-x = a+b := by abel
  simpa only [h1,h2,h3] using And.intro ha (And.intro hb hc)

/-- Every translation of an arithmetic solution loses one of its three edges
when a graph is made triangle-free. -/
theorem solution_deleted_edge_cover (A B C : Finset G)
    (H : SimpleGraph (G ⊕ G ⊕ G)) [DecidableRel H.Adj] (hfree : H.CliqueFree 3)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) (hc : a+b ∈ C) (x : G) :
    edge01 (a,x) ∈ (graph (indices A B C)).edgeFinset \ H.edgeFinset ∨
      edge12 (b,x+a) ∈ (graph (indices A B C)).edgeFinset \ H.edgeFinset ∨
      edge02 (a+b,x) ∈ (graph (indices A B C)).edgeFinset \ H.edgeFinset := by
  have hidx := translated_index_mem A B C ha hb hc x
  have hG01 := Graph.in₀₁_iff.mpr ⟨x+a+b,hidx⟩
  have hG02 := Graph.in₀₂_iff.mpr ⟨x+a,hidx⟩
  have hG12 := Graph.in₁₂_iff.mpr ⟨x,hidx⟩
  have hnot : ¬(H.Adj (in₀ x) (in₁ (x+a)) ∧ H.Adj (in₀ x) (in₂ (x+a+b)) ∧
      H.Adj (in₁ (x+a)) (in₂ (x+a+b))) := by
    rintro ⟨h01,h02,h12⟩
    exact hfree _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨h01,h02,h12⟩)
  have hcases : ¬H.Adj (in₀ x) (in₁ (x+a)) ∨
      ¬H.Adj (in₁ (x+a)) (in₂ (x+a+b)) ∨ ¬H.Adj (in₀ x) (in₂ (x+a+b)) := by
    tauto
  rcases hcases with h01 | h12 | h02
  · exact Or.inl (Finset.mem_sdiff.mpr
      ⟨by simpa [edge01] using hG01, fun h => h01 (by simpa [edge01] using h)⟩)
  · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr
      ⟨by simpa [edge12] using hG12, fun h => h12 (by simpa [edge12] using h)⟩))
  · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr
      ⟨by simpa [edge02,add_assoc] using hG02,
        fun h => h02 (by simpa [edge02,add_assoc] using h)⟩))

/-- For any arithmetic solution, the three deletion counts add to at least the group size. -/
theorem solution_deleted_roots_bound (A B C : Finset G)
    (H : SimpleGraph (G ⊕ G ⊕ G)) [DecidableRel H.Adj] (hfree : H.CliqueFree 3)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) (hc : a+b ∈ C) :
    (Fintype.card G : ℝ) ≤
      (removedRoots edge01 ((graph (indices A B C)).edgeFinset \ H.edgeFinset) a).card +
      (removedRoots edge12 ((graph (indices A B C)).edgeFinset \ H.edgeFinset) b).card +
      (removedRoots edge02 ((graph (indices A B C)).edgeFinset \ H.edgeFinset) (a+b)).card := by
  classical
  let D := (graph (indices A B C)).edgeFinset \ H.edgeFinset
  let R1 := removedRoots edge01 D a
  let R2 := Finset.univ.filter (fun x : G => edge12 (b,x+a) ∈ D)
  let R3 := removedRoots edge02 D (a+b)
  have hsub : (Finset.univ : Finset G) ⊆ R1 ∪ R2 ∪ R3 := by
    intro x hx
    have h := solution_deleted_edge_cover A B C H hfree ha hb hc x
    rcases h with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h3⟩)
  have hR2 : R2.card = (removedRoots edge12 D b).card :=
    Finset.card_equiv (Equiv.addRight a) (fun x => by simp only [R2,removedRoots,Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.coe_addRight])
  have hbound : Fintype.card G ≤ R1.card+R2.card+R3.card := by
    calc
      _ = (Finset.univ : Finset G).card := (Finset.card_univ).symm
      _ ≤ (R1 ∪ R2 ∪ R3).card := Finset.card_le_card hsub
      _ ≤ (R1 ∪ R2).card+R3.card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  rw [hR2] at hbound
  exact_mod_cast hbound

end Submission.Lib.BR3ArithmeticRemoval

namespace Submission.Lib.BR3ArithmeticRemoval

open SimpleGraph.TripartiteFromTriangles

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Finite arithmetic removal for `a+b=c`, with an explicit positive bound from
Mathlib's triangle-removal theorem. -/
theorem remove_solutions (A B C : Finset G) {ρ : ℝ} (hρ : 0 < ρ)
    (hsol : (((A.product B).filter (fun p => p.1+p.2 ∈ C)).card : ℝ) ≤
      SimpleGraph.triangleRemovalBound (ρ/100)*(Fintype.card G : ℝ)^2) :
    ∃ X ⊆ A, ∃ Y ⊆ B, ∃ Z ⊆ C,
      (X.card : ℝ) ≤ ρ*Fintype.card G ∧
      (Y.card : ℝ) ≤ ρ*Fintype.card G ∧
      (Z.card : ℝ) ≤ ρ*Fintype.card G ∧
      ∀ a ∈ A \ X, ∀ b ∈ B \ Y, a+b ∉ C \ Z := by
  classical
  let N : ℝ := Fintype.card G
  let F := graph (indices A B C)
  let ε : ℝ := ρ/100
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hboundpos := SimpleGraph.triangleRemovalBound_pos hε
  have htri : ((F.cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound ε*(Fintype.card (G ⊕ G ⊕ G) : ℝ)^3 := by
    have hc : ((F.cliqueFinset 3).card : ℝ) ≤
        N * (((A.product B).filter (fun p => p.1+p.2 ∈ C)).card : ℝ) := by
      dsimp only [F, N]
      exact_mod_cast graph_triangles_card_le A B C
    have hc' := hc.trans (mul_le_mul_of_nonneg_left hsol hN.le)
    have hV : (Fintype.card (G ⊕ G ⊕ G) : ℝ) = 3*N := by
      simp only [Fintype.card_sum, Nat.cast_add, N]
      ring
    rw [hV]
    have hp : 0 < SimpleGraph.triangleRemovalBound ε*N^3 := by positivity
    dsimp only [ε] at *
    nlinarith
  obtain ⟨H,hHF,hdec,hdel,hfree⟩ := SimpleGraph.triangle_removal (G := F) (ε := ε) htri
  letI := hdec
  let D := F.edgeFinset \ H.edgeFinset
  have hDcast : (D.card : ℝ) = (F.edgeFinset.card : ℝ)-H.edgeFinset.card := by
    dsimp only [D]
    rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hHF),
      Nat.cast_sub (Finset.card_le_card (SimpleGraph.edgeFinset_mono hHF))]
  have hD : (D.card : ℝ) < 9*(ρ/100)*N^2 := by
    rw [hDcast]
    convert hdel using 1
    simp only [ε, N, Fintype.card_sum, Nat.cast_pow, Nat.cast_add]
    ring
  let q : ℝ := N/3
  let X := A.filter (fun a => q ≤ ((removedRoots edge01 D a).card : ℝ))
  let Y := B.filter (fun b => q ≤ ((removedRoots edge12 D b).card : ℝ))
  let Z := C.filter (fun c => q ≤ ((removedRoots edge02 D c).card : ℝ))
  have hpopular (P : Finset G) (e : G × G → Sym2 (G ⊕ G ⊕ G))
      (he : Function.Injective e)
      (hP : ∀ a ∈ P, q ≤ ((removedRoots e D a).card : ℝ)) : (P.card : ℝ) ≤ ρ*N := by
    have hp := popular_labels_bound P e he D q hP
    apply (mul_le_mul_iff_left₀ hN).mp
    dsimp only [q] at hp
    have hnonneg : 0 ≤ ρ*N^2 := by positivity
    nlinarith
  refine ⟨X,Finset.filter_subset _ _,Y,Finset.filter_subset _ _,Z,Finset.filter_subset _ _,
    hpopular X edge01 edge01_injective (fun a ha => (Finset.mem_filter.mp ha).2),
    hpopular Y edge12 edge12_injective (fun b hb => (Finset.mem_filter.mp hb).2),
    hpopular Z edge02 edge02_injective (fun c hc => (Finset.mem_filter.mp hc).2),?_⟩
  intro a ha b hb hc
  obtain ⟨haA,haX⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbB,hbY⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hcC,hcZ⟩ := Finset.mem_sdiff.mp hc
  have ha' : ((removedRoots edge01 D a).card : ℝ) < q := lt_of_not_ge
    (fun h => haX (Finset.mem_filter.mpr ⟨haA,h⟩))
  have hb' : ((removedRoots edge12 D b).card : ℝ) < q := lt_of_not_ge
    (fun h => hbY (Finset.mem_filter.mpr ⟨hbB,h⟩))
  have hc' : ((removedRoots edge02 D (a+b)).card : ℝ) < q := lt_of_not_ge
    (fun h => hcZ (Finset.mem_filter.mpr ⟨hcC,h⟩))
  have hcover := solution_deleted_roots_bound A B C H hfree haA hbB hcC
  change N ≤ (removedRoots edge01 D a).card + (removedRoots edge12 D b).card +
    (removedRoots edge02 D (a+b)).card at hcover
  dsimp only [q] at ha' hb' hc'
  linarith

end Submission.Lib.BR3ArithmeticRemoval

namespace Submission.Lib.BR3ArithmeticRemoval

/-- Casting a short initial interval into a cyclic group loses no labels. -/
theorem natCast_injOn_below (m : ℕ) :
    Set.InjOn (fun a : ℕ => (a : ZMod m)) (Set.Iio m) := by
  intro a ha b hb hab
  have h := (ZMod.natCast_eq_natCast_iff' a b m).mp hab
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

/-- On intervals shorter than the modulus, cyclic and ordinary solutions agree. -/
theorem nat_solution_card_eq_cyclic (A B C : Finset ℕ) (m : ℕ)
    (hA : ∀ a ∈ A, a < m) (hB : ∀ b ∈ B, b < m)
    (hC : ∀ c ∈ C, c < m) (hAB : ∀ a ∈ A, ∀ b ∈ B, a+b < m) :
    ((A.product B).filter (fun p => p.1+p.2 ∈ C)).card =
      (((A.image (fun a : ℕ => (a : ZMod m))).product
        (B.image (fun b : ℕ => (b : ZMod m)))).filter
          (fun p => p.1+p.2 ∈ C.image (fun c : ℕ => (c : ZMod m)))).card := by
  classical
  apply Finset.card_bij (fun p _ => ((p.1 : ZMod m),(p.2 : ZMod m)))
  · intro p hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p.1,ha,rfl⟩,
      Finset.mem_image.mpr ⟨p.2,hb,rfl⟩⟩,?_⟩
    exact Finset.mem_image.mpr ⟨p.1+p.2,hc,by simp only [Nat.cast_add]⟩
  · intro p hp q hq hpq
    obtain ⟨hp,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,_⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpa,hpb⟩ := Finset.mem_product.mp hp
    obtain ⟨hqa,hqb⟩ := Finset.mem_product.mp hq
    apply Prod.ext
    · exact natCast_injOn_below m (hA _ hpa) (hA _ hqa) (congrArg Prod.fst hpq)
    · exact natCast_injOn_below m (hB _ hpb) (hB _ hqb) (congrArg Prod.snd hpq)
  · intro p hp
    obtain ⟨hp,hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpa,hpb⟩ := Finset.mem_product.mp hp
    obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hpa
    obtain ⟨b,hb,heb⟩ := Finset.mem_image.mp hpb
    obtain ⟨c,hc,hec⟩ := Finset.mem_image.mp hpc
    have heq : a+b=c := natCast_injOn_below m (hAB a ha b hb) (hC c hc)
      (by simpa only [Nat.cast_add,hea,heb] using hec.symm)
    refine ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩,?_⟩
    · simpa only [heq] using hc
    · exact Prod.ext hea heb

/-- Arithmetic removal on `[0,n]`, with each deleted set measured against `n`.
The output set may occupy `[0,2n]`. -/
theorem remove_nat_solutions (A B C : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n)
    (hC : ∀ c ∈ C, c ≤ 2*n) {ρ : ℝ} (hρ : 0 < ρ)
    (hsol : (((A.product B).filter (fun p => p.1+p.2 ∈ C)).card : ℝ) ≤
      SimpleGraph.triangleRemovalBound (ρ/500)*(n : ℝ)^2) :
    ∃ X ⊆ A, ∃ Y ⊆ B, ∃ Z ⊆ C,
      (X.card : ℝ) ≤ ρ*n ∧ (Y.card : ℝ) ≤ ρ*n ∧ (Z.card : ℝ) ≤ ρ*n ∧
      ∀ a ∈ A \ X, ∀ b ∈ B \ Y, a+b ∉ C \ Z := by
  classical
  let m := 4*n+1
  have hm : 0 < m := by dsimp only [m]; omega
  letI : NeZero m := ⟨by omega⟩
  let Ac := A.image (fun a : ℕ => (a : ZMod m))
  let Bc := B.image (fun b : ℕ => (b : ZMod m))
  let Cc := C.image (fun c : ℕ => (c : ZMod m))
  have hAm : ∀ a ∈ A, a < m := fun a ha => by have := hA a ha; dsimp only [m]; omega
  have hBm : ∀ b ∈ B, b < m := fun b hb => by have := hB b hb; dsimp only [m]; omega
  have hCm : ∀ c ∈ C, c < m := fun c hc => by have := hC c hc; dsimp only [m]; omega
  have hc := nat_solution_card_eq_cyclic A B C m hAm hBm hCm
    (fun a ha b hb => by have := hA a ha; have := hB b hb; dsimp only [m]; omega)
  have hcyc : (((Ac.product Bc).filter (fun p => p.1+p.2 ∈ Cc)).card : ℝ) ≤
      SimpleGraph.triangleRemovalBound ((ρ/5)/100)*(Fintype.card (ZMod m) : ℝ)^2 := by
    have he : (ρ/5)/100=ρ/500 := by ring
    rw [he,ZMod.card]
    change _ ≤ SimpleGraph.triangleRemovalBound (ρ/500)*(m : ℝ)^2
    have hmge : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by dsimp only [m]; omega)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpos := (SimpleGraph.triangleRemovalBound_pos (show 0 < ρ/500 by positivity)).le
    have hs : (((Ac.product Bc).filter (fun p => p.1+p.2 ∈ Cc)).card : ℝ) ≤
        SimpleGraph.triangleRemovalBound (ρ/500)*(n : ℝ)^2 := by
      simpa only [Ac,Bc,Cc,← hc] using hsol
    exact hs.trans (mul_le_mul_of_nonneg_left (by nlinarith) hpos)
  obtain ⟨X,hX,Y,hY,Z,hZ,hXc,hYc,hZc,hclean⟩ := remove_solutions Ac Bc Cc
    (show 0 < ρ/5 by positivity) hcyc
  let Xn := A.filter (fun a : ℕ => (a : ZMod m) ∈ X)
  let Yn := B.filter (fun b : ℕ => (b : ZMod m) ∈ Y)
  let Zn := C.filter (fun c : ℕ => (c : ZMod m) ∈ Z)
  have hsize (P : Finset ℕ) (Q : Finset (ZMod m))
      (hP : ∀ p ∈ P, p < m) (hQ : (Q.card : ℝ) ≤ (ρ/5)*Fintype.card (ZMod m)) :
      ((P.filter (fun p : ℕ => (p : ZMod m) ∈ Q)).card : ℝ) ≤ ρ*n := by
    have hcard : (P.filter (fun p : ℕ => (p : ZMod m) ∈ Q)).card ≤ Q.card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ => (p : ZMod m))
      · intro p hp; exact (Finset.mem_filter.mp hp).2
      · intro a ha b hb hab
        exact natCast_injOn_below m (hP a (Finset.mem_filter.mp ha).1)
          (hP b (Finset.mem_filter.mp hb).1) hab
    have hmle : (m : ℝ) ≤ 5*n := by exact_mod_cast (show m ≤ 5*n by dsimp only [m]; omega)
    rw [ZMod.card] at hQ
    have hcast : ((P.filter (fun p : ℕ => (p : ZMod m) ∈ Q)).card : ℝ) ≤ Q.card := by exact_mod_cast hcard
    exact hcast.trans (hQ.trans (by nlinarith))
  refine ⟨Xn,Finset.filter_subset _ _,Yn,Finset.filter_subset _ _,Zn,Finset.filter_subset _ _,
    hsize A X hAm hXc,hsize B Y hBm hYc,hsize C Z hCm hZc,?_⟩
  intro a ha b hb hc
  obtain ⟨haA,haX⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbB,hbY⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hcC,hcZ⟩ := Finset.mem_sdiff.mp hc
  apply hclean (a : ZMod m) (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨a,haA,rfl⟩,
    fun h => haX (Finset.mem_filter.mpr ⟨haA,h⟩)⟩)
    (b : ZMod m) (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨b,hbB,rfl⟩,
    fun h => hbY (Finset.mem_filter.mpr ⟨hbB,h⟩)⟩)
  apply Finset.mem_sdiff.mpr
  constructor
  · exact Finset.mem_image.mpr ⟨a+b,hcC,by simp only [Nat.cast_add]⟩
  · intro h
    apply hcZ
    exact Finset.mem_filter.mpr ⟨hcC,by simpa only [Nat.cast_add] using h⟩

end Submission.Lib.BR3ArithmeticRemoval

namespace Submission.Lib.BR3ArithmeticRemoval

open scoped BigOperators

/-- Sums up to `n` having at least `τ*n` representations. -/
noncomputable def popularSums (A B : Finset ℕ) (n : ℕ) (τ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 0 n).filter (fun c => τ*n ≤
    (((A.product B).filter (fun p => p.1+p.2=c)).card : ℝ))

theorem mem_popularSums {A B : Finset ℕ} {n c : ℕ} {τ : ℝ} :
    c ∈ popularSums A B n τ ↔ c ≤ n ∧ τ*n ≤
      (((A.product B).filter (fun p => p.1+p.2=c)).card : ℝ) := by
  classical
  simp only [popularSums,Finset.mem_filter,Finset.mem_Icc,Nat.zero_le,true_and]

/-- Few solutions land in a set whose individual representation counts are small. -/
theorem unpopular_solution_bound (A B C : Finset ℕ) {r : ℝ}
    (hr : ∀ c ∈ C, (((A.product B).filter (fun p => p.1+p.2=c)).card : ℝ) ≤ r) :
    (((A.product B).filter (fun p => p.1+p.2 ∈ C)).card : ℝ) ≤ C.card*r := by
  have hc := Finset.card_eq_sum_card_fiberwise (s := (A.product B).filter
    (fun p => p.1+p.2 ∈ C)) (t := C) (f := fun p : ℕ × ℕ => p.1+p.2)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hc,Nat.cast_sum]
  calc
    _ ≤ ∑ c ∈ C, r := by
      apply Finset.sum_le_sum
      intro c hc
      have hsub : (((A.product B).filter (fun p => p.1+p.2 ∈ C)).filter
          (fun p => p.1+p.2=c)) ⊆ (A.product B).filter (fun p => p.1+p.2=c) := by
        intro p hp
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,he⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hr c hc)
    _ = C.card*r := by simp

/-- Arithmetic removal makes the remaining sumset popular, apart from a small
set of output labels. The threshold depends only on the deletion budget. -/
theorem remove_unpopular_sums {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ n : ℕ, 0 < n → ∀ A B : Finset ℕ,
      (∀ a ∈ A, a ≤ n) → (∀ b ∈ B, b ≤ n) →
      ∃ X ⊆ A, ∃ Y ⊆ B, ∃ Z ⊆ Finset.Icc 0 n,
        (X.card : ℝ) ≤ ρ*n ∧ (Y.card : ℝ) ≤ ρ*n ∧ (Z.card : ℝ) ≤ ρ*n ∧
        ∀ a ∈ A \ X, ∀ b ∈ B \ Y, a+b ≤ n →
          a+b ∈ popularSums A B n τ ∪ Z := by
  classical
  let η := SimpleGraph.triangleRemovalBound (ρ/500)
  have hη : 0 < η := SimpleGraph.triangleRemovalBound_pos (by positivity)
  refine ⟨η/2,by positivity,?_⟩
  intro n hn A B hA hB
  let C := Finset.Icc 0 n \ popularSums A B n (η/2)
  have hC : ∀ c ∈ C, c ≤ 2*n := by
    intro c hc
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hc).1).2
    omega
  have hCcard : (C.card : ℝ) ≤ 2*n := by
    have hc := Finset.card_le_card (show C ⊆ Finset.Icc 0 n from Finset.sdiff_subset)
    have hn' : (n : ℝ)+1 ≤ 2*n := by exact_mod_cast (show n+1 ≤ 2*n by omega)
    have hcast : (C.card : ℝ) ≤ (n : ℝ)+1 := by
      simpa only [Nat.card_Icc, Nat.sub_zero,Nat.cast_add,Nat.cast_one] using
        (Nat.cast_le.mpr hc : (C.card : ℝ) ≤ (Finset.Icc 0 n).card)
    exact hcast.trans hn'
  have hrepr : ∀ c ∈ C, (((A.product B).filter (fun p => p.1+p.2=c)).card : ℝ) ≤ (η/2)*n := by
    intro c hc
    obtain ⟨hcn,hcp⟩ := Finset.mem_sdiff.mp hc
    have hcn' := (Finset.mem_Icc.mp hcn).2
    exact (lt_of_not_ge (fun h => hcp (mem_popularSums.mpr ⟨hcn',h⟩))).le
  have hsol : (((A.product B).filter (fun p => p.1+p.2 ∈ C)).card : ℝ) ≤ η*(n : ℝ)^2 := by
    calc
      _ ≤ C.card*((η/2)*n) := unpopular_solution_bound A B C hrepr
      _ ≤ (2*n)*((η/2)*n) := mul_le_mul_of_nonneg_right hCcard (by positivity)
      _ = η*(n : ℝ)^2 := by ring
  obtain ⟨X,hX,Y,hY,Z,hZ,hXc,hYc,hZc,hclean⟩ := remove_nat_solutions A B C hn hA hB hC hρ hsol
  refine ⟨X,hX,Y,hY,Z,fun c hc => (Finset.mem_sdiff.mp (hZ hc)).1,hXc,hYc,hZc,?_⟩
  intro a ha b hb hab
  by_cases hp : a+b ∈ popularSums A B n (η/2)
  · exact Finset.mem_union_left _ hp
  · have hz : a+b ∈ Z := by
      by_contra h
      exact hclean a ha b hb (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,hab⟩,hp⟩,h⟩)
    exact Finset.mem_union_right _ hz

end Submission.Lib.BR3ArithmeticRemoval

namespace Submission.Lib.BR3ArithmeticRemoval

open scoped BigOperators

/-- If every target belongs to many members of a family, one member covers at
least that fraction of any chosen target subset. -/
theorem popular_cover_step {I X : Type*} [DecidableEq X]
    (T : Finset I) (F : I → Finset X) (W : Finset X) (hT : T.Nonempty)
    (θ : ℝ) (hpop : ∀ x ∈ W, θ*T.card ≤ ((T.filter (fun t => x ∈ F t)).card : ℝ)) :
    ∃ t ∈ T, θ*W.card ≤ ((W ∩ F t).card : ℝ) := by
  classical
  have hdouble : (∑ t ∈ T, ((W ∩ F t).card : ℝ)) =
      ∑ x ∈ W, ((T.filter (fun t => x ∈ F t)).card : ℝ) := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := T) (t := W) (fun t x => x ∈ F t)
    simpa only [Finset.bipartiteAbove,Finset.bipartiteBelow,Finset.filter_mem_eq_inter,
      Nat.cast_sum] using congrArg (fun z : ℕ => (z : ℝ)) h
  have hlower : (W.card : ℝ)*(θ*T.card) ≤ ∑ x ∈ W,
      ((T.filter (fun t => x ∈ F t)).card : ℝ) := by
    calc
      _ = ∑ x ∈ W, θ*T.card := by simp
      _ ≤ _ := Finset.sum_le_sum hpop
  by_contra h
  push Not at h
  have hupper := Finset.sum_lt_sum_of_nonempty hT h
  rw [hdouble] at hupper
  simp only [Finset.sum_const, nsmul_eq_mul] at hupper
  nlinarith

/-- A bounded number of family members covers all but a prescribed fraction of
targets if every target belongs to a fixed positive fraction of the family. -/
theorem exists_bounded_popular_cover {I X : Type*} [DecidableEq I] [DecidableEq X]
    {θ ε : ℝ} (hθ : 0 < θ) (_hε : 0 < ε) (K : ℕ)
    (hK : 1 < (K : ℝ)*θ*ε)
    (T : Finset I) (F : I → Finset X) (U : Finset X) (hT : T.Nonempty)
    (hpop : ∀ x ∈ U, θ*T.card ≤ ((T.filter (fun t => x ∈ F t)).card : ℝ)) :
    ∃ J ⊆ T, J.card ≤ K ∧ ((U \ J.biUnion F).card : ℝ) ≤ ε*U.card := by
  classical
  have hind : ∀ k : ℕ, ∃ J ⊆ T, J.card ≤ k ∧
      (((U \ J.biUnion F).card : ℝ) ≤ ε*U.card ∨
        (k : ℝ)*θ*ε*U.card ≤ ((U ∩ J.biUnion F).card : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨∅,Finset.empty_subset _,by simp,Or.inr ?_⟩
      simp
    | succ k ih =>
      obtain ⟨J,hJT,hJk,hgood⟩ := ih
      by_cases hdone : ((U \ J.biUnion F).card : ℝ) ≤ ε*U.card
      · exact ⟨J,hJT,hJk.trans (Nat.le_succ _),Or.inl hdone⟩
      have hbad : ε*U.card < ((U \ J.biUnion F).card : ℝ) := lt_of_not_ge hdone
      have hmass := hgood.resolve_left hdone
      obtain ⟨t,ht,hgain⟩ := popular_cover_step T F (U \ J.biUnion F) hT θ
        (fun x hx => hpop x (Finset.mem_sdiff.mp hx).1)
      have hd : Disjoint (U ∩ J.biUnion F) ((U \ J.biUnion F) ∩ F t) := by
        apply Finset.disjoint_left.mpr
        intro x hx hx'
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx').1).2
          (Finset.mem_inter.mp hx).2
      have hsub : (U ∩ J.biUnion F) ∪ ((U \ J.biUnion F) ∩ F t) ⊆
          U ∩ (insert t J).biUnion F := by
        intro x hx
        rw [Finset.biUnion_insert]
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
            Finset.mem_union_right _ (Finset.mem_inter.mp hx).2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1,
            Finset.mem_union_left _ (Finset.mem_inter.mp hx).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at hc
      have hc' : ((U ∩ J.biUnion F).card : ℝ) +
          (((U \ J.biUnion F) ∩ F t).card : ℝ) ≤
          ((U ∩ (insert t J).biUnion F).card : ℝ) := by exact_mod_cast hc
      refine ⟨insert t J,Finset.insert_subset ht hJT,
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hJk),Or.inr ?_⟩
      rw [Nat.cast_add,Nat.cast_one]
      have hg := mul_le_mul_of_nonneg_left hbad.le hθ.le
      nlinarith
  obtain ⟨J,hJT,hJK,hgood⟩ := hind K
  refine ⟨J,hJT,hJK,?_⟩
  rcases hgood with hgood | hmass
  · exact hgood
  · by_cases hU : U.Nonempty
    · have hUc : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
      have hc : ((U ∩ J.biUnion F).card : ℝ) ≤ U.card :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
      nlinarith
    · have he : U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      simp [he]

/-- The number of covering sets depends only on the popularity and error. -/
theorem popular_cover_budget {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (I X : Type*) [DecidableEq I] [DecidableEq X],
      ∀ (T : Finset I) (F : I → Finset X) (U : Finset X), T.Nonempty →
      (∀ x ∈ U, θ*T.card ≤ ((T.filter (fun t => x ∈ F t)).card : ℝ)) →
      ∃ J ⊆ T, J.card ≤ K ∧ ((U \ J.biUnion F).card : ℝ) ≤ ε*U.card := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/(θ*ε))
  have hK' : 1 < (K : ℝ)*θ*ε := by
    have hpos : 0 < θ*ε := mul_pos hθ hε
    have h := (div_lt_iff₀ hpos).mp hK
    nlinarith
  exact ⟨K,fun _ _ _ _ T F U hT hp => exists_bounded_popular_cover hθ hε K hK' T F U hT hp⟩

end Submission.Lib.BR3ArithmeticRemoval

namespace Submission.Lib.BR3ArithmeticRemoval

open scoped Pointwise

/-- Thickening can multiply the uncovered population by at most the size of
the thickening set. -/
theorem add_sdiff_card_le (P V Q : Finset ℕ) :
    ((P+Q) \ (V+Q)).card ≤ (P \ V).card*Q.card := by
  have hsub : (P+Q) \ (V+Q) ⊆ (P \ V)+Q := by
    intro x hx
    obtain ⟨hx,hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_add.mp hx
    apply Finset.mem_add.mpr
    refine ⟨p,Finset.mem_sdiff.mpr ⟨hp,?_⟩,q,hq,rfl⟩
    intro h
    exact hnot (Finset.mem_add.mpr ⟨p,h,q,hq,rfl⟩)
  exact (Finset.card_le_card hsub).trans Finset.card_add_le

/-- Fixing the second summand uniquely fixes a representation of a sum. -/
theorem representation_card_le_translate_multiplicity (A B : Finset ℕ) (x : ℕ) :
    ((A.product B).filter (fun p => p.1+p.2=x)).card ≤
      (B.filter (fun b => x ∈ A.image (fun a => a+b))).card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨hb,Finset.mem_image.mpr ⟨p.1,ha,he⟩⟩
  · intro p hp q hq hpq
    obtain ⟨_,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hq⟩ := Finset.mem_filter.mp hq
    apply Prod.ext _ hpq
    exact Nat.add_right_cancel (show p.1+p.2=q.1+p.2 by simpa only [hpq,hq] using hp)

/-- Uniformly boundedly many translates cover almost all popular sums, including
any fixed finite thickening. The bound is independent of the interval length. -/
theorem bounded_popular_translates {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (L : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ A B : Finset ℕ,
      B.Nonempty → (∀ b ∈ B, b ≤ n) →
      ∃ J ⊆ B, J.card ≤ K ∧
        (((popularSums A B n τ + Finset.Icc 0 L) \
          ((A+J)+Finset.Icc 0 L)).card : ℝ) ≤ ε*n := by
  classical
  let r : ℝ := ε/(2*((L : ℝ)+1))
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨K,hK⟩ := popular_cover_budget (show 0 < τ/2 by positivity) hr
  refine ⟨K,?_⟩
  intro n hn A B hB hBn
  let P := popularSums A B n τ
  let F := fun b : ℕ => A.image (fun a => a+b)
  have hBcard : (B.card : ℝ) ≤ 2*n := by
    have hs : B ⊆ Finset.Icc 0 n := fun b hb => Finset.mem_Icc.mpr ⟨Nat.zero_le _,hBn b hb⟩
    have h : (B.card : ℝ) ≤ (Finset.Icc 0 n).card := Nat.cast_le.mpr (Finset.card_le_card hs)
    simp only [Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one] at h
    have hn' : (n : ℝ)+1 ≤ 2*n := by exact_mod_cast (show n+1 ≤ 2*n by omega)
    exact h.trans hn'
  have hPcard : (P.card : ℝ) ≤ 2*n := by
    have hs : P ⊆ Finset.Icc 0 n := Finset.filter_subset _ _
    have h : (P.card : ℝ) ≤ (Finset.Icc 0 n).card := Nat.cast_le.mpr (Finset.card_le_card hs)
    simp only [Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one] at h
    have hn' : (n : ℝ)+1 ≤ 2*n := by exact_mod_cast (show n+1 ≤ 2*n by omega)
    exact h.trans hn'
  have hpop : ∀ x ∈ P, (τ/2)*B.card ≤ ((B.filter (fun b => x ∈ F b)).card : ℝ) := by
    intro x hx
    have hx' := (mem_popularSums.mp hx).2
    have hc : (((A.product B).filter (fun p => p.1+p.2=x)).card : ℝ) ≤
        ((B.filter (fun b => x ∈ F b)).card : ℝ) :=
      Nat.cast_le.mpr (representation_card_le_translate_multiplicity A B x)
    have hb := mul_le_mul_of_nonneg_left hBcard (show 0 ≤ τ/2 by positivity)
    nlinarith
  obtain ⟨J,hJB,hJK,hmiss⟩ := hK ℕ ℕ B F P hB hpop
  have heq : J.biUnion F = A+J := by
    ext x
    simp only [Finset.mem_biUnion,F,Finset.mem_image,Finset.mem_add]
    aesop
  rw [heq] at hmiss
  have hthick := add_sdiff_card_le P (A+J) (Finset.Icc 0 L)
  have hthick' : (((P+Finset.Icc 0 L) \ ((A+J)+Finset.Icc 0 L)).card : ℝ) ≤
      ((P \ (A+J)).card : ℝ)*((L : ℝ)+1) := by
    exact_mod_cast (by simpa only [Nat.card_Icc,Nat.sub_zero] using hthick)
  refine ⟨J,hJB,hJK,?_⟩
  calc
    _ ≤ ((P \ (A+J)).card : ℝ)*((L : ℝ)+1) := hthick'
    _ ≤ (r*P.card)*((L : ℝ)+1) := mul_le_mul_of_nonneg_right hmiss (by positivity)
    _ ≤ (r*(2*n))*((L : ℝ)+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPcard hr.le) (by positivity)
    _ = ε*n := by dsimp only [r]; field_simp

end Submission.Lib.BR3ArithmeticRemoval

namespace Submission.Lib.BR3ArithmeticRemoval

open scoped Pointwise
open Submission.Lib.BR3ABCEnergy

/-- A common filter increases a cardinality comparison by at most the original
uncovered population. -/
theorem card_filter_le_card_filter_add_sdiff {X : Type*} [DecidableEq X]
    (V W : Finset X) (p : X → Prop) [DecidablePred p] :
    (V.filter p).card ≤ (W.filter p).card+(V \ W).card := by
  have hs : V.filter p ⊆ W.filter p ∪ (V \ W) := by
    intro x hx
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
    by_cases hw : x ∈ W
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hw⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

/-- Arithmetic removal and bounded popular covering convert any deletion-stable
sumset lower bound into one using boundedly many translates. -/
theorem bounded_translate_lower_bound {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ A B : Finset ℕ,
      B.Nonempty → (∀ a ∈ A, a ≤ n) → (∀ b ∈ B, b ≤ n) →
      ∀ M : ℝ,
      (∀ X ⊆ A, ∀ Y ⊆ B, (X.card : ℝ) ≤ ρ*n → (Y.card : ℝ) ≤ ρ*n →
        M ≤ ((positivePrefix (((A \ X)+(B \ Y))+Finset.Icc 0 2) n).card : ℝ)) →
      ∃ J ⊆ B, J.card ≤ K ∧
        M-(3*ρ+ε)*n ≤ ((positivePrefix ((A+J)+Finset.Icc 0 2) n).card : ℝ) := by
  classical
  obtain ⟨τ,hτ,hrem⟩ := remove_unpopular_sums hρ
  obtain ⟨K,hK⟩ := bounded_popular_translates hτ hε 2
  refine ⟨K,?_⟩
  intro n hn A B hB hA hBn M hM
  obtain ⟨X,hX,Y,hY,Z,hZ,hXc,hYc,hZc,hclean⟩ := hrem n hn A B hA hBn
  obtain ⟨J,hJB,hJK,hmiss⟩ := hK n hn A B hB hBn
  let Q : Finset ℕ := Finset.Icc 0 2
  let P := popularSums A B n τ
  let V := ((A \ X)+(B \ Y))+Q
  have hsub : positivePrefix V n ⊆ positivePrefix (P+Q) n ∪ (Z+Q) := by
    intro x hx
    obtain ⟨hx,hx0,hxn⟩ := mem_positivePrefix.mp hx
    obtain ⟨s,hs,q,hq,heq⟩ := Finset.mem_add.mp hx
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.mem_add.mp hs
    have hsle : a+b ≤ n := by omega
    have h := hclean a ha b hb hsle
    rcases Finset.mem_union.mp h with hp | hz
    · apply Finset.mem_union_left
      exact mem_positivePrefix.mpr ⟨Finset.mem_add.mpr ⟨a+b,hp,q,hq,by omega⟩,hx0,hxn⟩
    · exact Finset.mem_union_right _ (Finset.mem_add.mpr ⟨a+b,hz,q,hq,by omega⟩)
  have hbound : ((positivePrefix V n).card : ℝ) ≤
      ((positivePrefix (P+Q) n).card : ℝ)+3*ρ*n := by
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hz := Finset.card_add_le (s := Z) (t := Q)
    have hz' : ((Z+Q).card : ℝ) ≤ 3*(Z.card : ℝ) := by
      exact_mod_cast (by simpa [Q,Nat.card_Icc,mul_comm] using hz)
    have hc' : ((positivePrefix V n).card : ℝ) ≤
        ((positivePrefix (P+Q) n).card : ℝ)+((Z+Q).card : ℝ) := by exact_mod_cast hc
    linarith
  have hpopbound : ((positivePrefix (P+Q) n).card : ℝ) ≤
      ((positivePrefix ((A+J)+Q) n).card : ℝ)+ε*n := by
    have h := card_filter_le_card_filter_add_sdiff (P+Q) ((A+J)+Q)
      (fun x => 0 < x ∧ x ≤ n)
    have h' : ((positivePrefix (P+Q) n).card : ℝ) ≤
        ((positivePrefix ((A+J)+Q) n).card : ℝ)+
          (((P+Q) \ ((A+J)+Q)).card : ℝ) := by exact_mod_cast h
    have hm : (((P+Q) \ ((A+J)+Q)).card : ℝ) ≤ ε*n := hmiss
    linarith
  refine ⟨J,hJB,hJK,?_⟩
  have hm := hM X hX Y hY hXc hYc
  change M ≤ ((positivePrefix V n).card : ℝ) at hm
  linarith

end Submission.Lib.BR3ArithmeticRemoval
