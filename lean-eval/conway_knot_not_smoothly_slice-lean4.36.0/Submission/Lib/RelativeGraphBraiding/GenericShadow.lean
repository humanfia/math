-- Adapted from: here:o004
import Mathlib
import Submission.Lib.KnotTrace

namespace Submission.Lib.RelativeGraphBraiding.GenericShadow

open Set AffineSubspace
open Submission.Lib.KnotTrace (Plane)

noncomputable section

abbrev Flat := AffineSubspace ℝ Plane

/-- All lines spanned by pairs of marked vertices, including singleton spans. -/
def secants (V : Set Plane) : Set Flat :=
  (fun e : Plane × Plane => line[ℝ,e.1,e.2]) '' (V ×ˢ V)

theorem mem_secants {V : Set Plane} {L : Flat} :
    L ∈ secants V ↔ ∃ a ∈ V, ∃ b ∈ V, line[ℝ,a,b] = L := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨(a,b),⟨ha,hb⟩,rfl⟩

theorem secants_finite {V : Set Plane} (hV : V.Finite) : (secants V).Finite :=
  (hV.prod hV).image _

theorem secants_mono {V W : Set Plane} (h : V ⊆ W) : secants V ⊆ secants W :=
  image_mono (Set.prod_mono h h)

theorem secants_inter_single {V : Set Plane} {L M : Flat} (hL : L ∈ secants V)
    (hM : M ∈ secants V) (ne : L ≠ M) : ((L : Set Plane) ∩ M).Subsingleton := by
  obtain ⟨a,_,b,_,rfl⟩ := mem_secants.mp hL
  obtain ⟨c,_,d,_,rfl⟩ := mem_secants.mp hM
  intro p hp q hq
  by_contra neq
  exact ne ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp.1 hq.1 neq).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hp.2 hq.2 neq))

/-- All crossings of distinct infinite secants. This includes shared vertices. -/
def intersections (V : Set Plane) : Set Plane :=
  {p | ∃ L ∈ secants V, ∃ M ∈ secants V, L ≠ M ∧ p ∈ L ∧ p ∈ M}

theorem intersections_finite {V : Set Plane} (hV : V.Finite) : (intersections V).Finite := by
  let S := {e : Flat × Flat | e ∈ secants V ×ˢ secants V ∧ e.1 ≠ e.2}
  have finite : S.Finite := ((secants_finite hV).prod (secants_finite hV)).subset fun _ h => h.1
  have all := finite.biUnion (fun e h => (secants_inter_single h.1.1 h.1.2 h.2).finite)
  apply all.subset
  rintro p ⟨L,hL,M,hM,ne,hp,hq⟩
  exact mem_iUnion₂.mpr ⟨(L,M),⟨⟨hL,hM⟩,ne⟩,hp,hq⟩

/-- Any open placement region has a point off every secant of a finite set. -/
theorem avoid_secants {V U : Set Plane} (hV : V.Finite) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∀ L ∈ secants V, q ∉ L := by
  have proper (a b : Plane) : line[ℝ,a,b] ≠ ⊤ := by
    have hc : ({a,b} : Set Plane).encard ≤ Module.finrank ℝ Plane :=
      (Set.encard_insert_le {b} a).trans_eq (by simp [Submission.Lib.KnotTrace.Plane, Module.finrank_prod]; norm_num)
    simpa using affineSpan_image_ne_top_of_encard_le_finrank ℝ hc (id : Plane → Plane)
  have := (secants_finite hV).to_subtype
  have dense (L : secants V) : Dense ((L.val : Set Plane)ᶜ) := by
    obtain ⟨a,_,b,_,heq⟩ := mem_secants.mp L.property
    apply (isClosed_isNowhereDense_iff_compl.mp ⟨L.val.isClosed_of_finiteDimensional,?_⟩).2
    apply L.val.isClosed_of_finiteDimensional.isNowhereDense_iff.mpr
    apply not_nonempty_iff_eq_empty.mp
    exact fun h => proper a b (heq.trans (L.val.affineSpan_coe.symm.trans
      (L.val.convex.interior_nonempty_iff_affineSpan_eq_top.mp h)))
  obtain ⟨q,hq,hU⟩ := (dense_iInter_of_isOpen
    (fun L : secants V => L.val.isClosed_of_finiteDimensional.isOpen_compl) dense).exists_mem_open ho hne
  exact ⟨q,hU,fun L hL => mem_iInter.mp hq ⟨L,hL⟩⟩

/-- No marked vertex lies in the interior of another secant, and all
intersection points away from the vertices are ordinary double points. -/
structure Regular (V : Set Plane) : Prop where
  vertices : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∀ p ∈ V, p ∈ line[ℝ,a,b] → p = a ∨ p = b
  crossings : ∀ p ∉ V, ∀ L ∈ secants V, ∀ M ∈ secants V, ∀ N ∈ secants V,
    p ∈ L → p ∈ M → p ∈ N → L = M ∨ M = N ∨ L = N

theorem regular_empty : Regular ∅ := by
  constructor <;> simp [secants]

private theorem classify {q : Plane} {V : Set Plane} {L : Flat} (hL : L ∈ secants (insert q V)) :
    L ∈ secants V ∨ L = line[ℝ,q,q] ∨ ∃ v ∈ V, L = line[ℝ,v,q] := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_secants.mp hL
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨b,hb,by rw [Set.pair_comm]⟩)
  · exact Or.inr (Or.inr ⟨a,ha,rfl⟩)
  · exact Or.inl (mem_secants.mpr ⟨a,ha,b,hb,rfl⟩)

private theorem secant_self {p q : Plane} (hp : p ∈ line[ℝ,q,q]) : p = q := by
  simpa [affineSpan_singleton] using hp

private theorem fresh_insert {V : Set Plane} {q : Plane} (reg : Regular V)
    (avoid : ∀ L ∈ secants (V ∪ intersections V), q ∉ L) : q ∉ V ∧ Regular (insert q V) := by
  have off {a b : Plane} (ha : a ∈ V ∪ intersections V) (hb : b ∈ V ∪ intersections V) :
      q ∉ line[ℝ,a,b] := avoid _ (mem_secants.mpr ⟨a,ha,b,hb,rfl⟩)
  have fresh : q ∉ V := fun h => off (Or.inl h) (Or.inl h) (left_mem_affineSpan_pair ..)
  have ends {a b : Plane} (ha : a ∈ V) (hb : b ∈ V) (hm : b ∈ line[ℝ,a,q]) : b = a := by
    by_contra ne
    have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a q) hm (Ne.symm ne)
    exact off (Or.inl ha) (Or.inl hb) (eq ▸ right_mem_affineSpan_pair ℝ a q)
  refine ⟨fresh,⟨?_,?_⟩⟩
  · intro a ha b hb ab p hp hline
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (ab rfl).elim
    · rcases hp with rfl | hp
      · exact Or.inl rfl
      · exact Or.inr (ends hb hp (by rwa [Set.pair_comm] at hline))
    · rcases hp with rfl | hp
      · exact Or.inr rfl
      · exact Or.inl (ends ha hp hline)
    · rcases hp with rfl | hp
      · exact (off (Or.inl ha) (Or.inl hb) hline).elim
      · exact reg.vertices _ ha _ hb ab _ hp hline
  · intro p hp A hA B hB C hC pa pb pc
    have pq : p ≠ q := fun e => hp (Or.inl e)
    have pV : p ∉ V := fun h => hp (Or.inr h)
    have same {L M : Flat} (l : L ∈ secants (insert q V)) (m : M ∈ secants (insert q V))
        (pl : p ∈ L) (pm : p ∈ M) (ql : q ∈ L) (qm : q ∈ M) : L = M := by
      by_contra ne
      exact pq (secants_inter_single l m ne ⟨pl,pm⟩ ⟨ql,qm⟩)
    have old {L : Flat} (l : L ∈ secants (insert q V)) (ql : q ∉ L) : L ∈ secants V := by
      rcases classify l with h | rfl | ⟨v,_,rfl⟩
      · exact h
      · exact (ql (left_mem_affineSpan_pair ..)).elim
      · exact (ql (right_mem_affineSpan_pair ..)).elim
    have forbid {L M N : Flat} (l : L ∈ secants V) (m : M ∈ secants V) (n : N ∈ secants (insert q V))
        (pl : p ∈ L) (pm : p ∈ M) (pn : p ∈ N) (qn : q ∈ N) : L = M := by
      by_contra ne
      have meet : p ∈ intersections V := ⟨L,l,M,m,ne,pl,pm⟩
      rcases classify n with nold | rfl | ⟨v,hv,rfl⟩
      · exact avoid N (secants_mono subset_union_left nold) qn
      · exact pq (secant_self pn)
      · have vp : v ≠ p := fun e => pV (e ▸ hv)
        have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ v q) pn vp
        exact off (Or.inl hv) (Or.inr meet) (eq ▸ qn)
    by_cases qa : q ∈ A <;> by_cases qb : q ∈ B <;> by_cases qc : q ∈ C
    · exact Or.inl (same hA hB pa pb qa qb)
    · exact Or.inl (same hA hB pa pb qa qb)
    · exact Or.inr (Or.inr (same hA hC pa pc qa qc))
    · exact Or.inr (Or.inl (forbid (old hB qb) (old hC qc) hA pb pc pa qa))
    · exact Or.inr (Or.inl (same hB hC pb pc qb qc))
    · exact Or.inr (Or.inr (forbid (old hA qa) (old hC qc) hB pa pc pb qb))
    · exact Or.inl (forbid (old hA qa) (old hB qb) hC pa pb pc qc)
    · exact reg.crossings p pV A (old hA qa) B (old hB qb) C (old hC qc) pa pb pc

/-- Extend any prescribed finite regular diagram by an additional labeled
vertex in an arbitrary open region. The fixed vertices do not move. -/
theorem extend {V U : Set Plane} (hV : V.Finite) (reg : Regular V) (ho : IsOpen U)
    (hne : U.Nonempty) : ∃ q ∈ U, q ∉ V ∧ Regular (insert q V) := by
  obtain ⟨q,hq,avoid⟩ := avoid_secants (hV.union (intersections_finite hV)) ho hne
  exact ⟨q,hq,fresh_insert reg avoid⟩

/-- Simultaneous independent placements relative to the prescribed vertices. -/
theorem place {ι : Type*} [Finite ι] {V : Set Plane} (hV : V.Finite) (reg : Regular V)
    (U : ι → Set Plane) (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ f : ι → Plane, (∀ i, f i ∈ U i ∧ f i ∉ V) ∧ Function.Injective f ∧ Regular (V ∪ range f) := by
  classical
  let := Fintype.ofFinite ι
  have put (S : Finset ι) : ∃ f : ι → Plane, (∀ i ∈ S, f i ∈ U i ∧ f i ∉ V) ∧
      InjOn f (S : Set ι) ∧ Regular (V ∪ f '' (S : Set ι)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp,by simp,by simpa using reg⟩
    | @insert i S hi ih =>
      obtain ⟨f,hf,inj,old⟩ := ih
      obtain ⟨q,hq,fresh,new⟩ := extend (hV.union (S.finite_toSet.image f)) old (ho i) (hne i)
      let g := Function.update f i q
      have gi : g i = q := Function.update_self ..
      have fixed : EqOn g f (S : Set ι) := fun j hj =>
        Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
      have im : g '' (S : Set ι) = f '' (S : Set ι) := fixed.image_eq
      refine ⟨g,?_,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact gi ▸ ⟨hq,fun h => fresh (Or.inl h)⟩
        · rw [fixed hj]
          exact hf _ hj
      · rw [Finset.coe_insert,injOn_insert hi,gi,im]
        exact ⟨fun _ hx _ hy h => inj hx hy ((fixed hx).symm.trans (h.trans (fixed hy))),
          fun h => fresh (Or.inr h)⟩
      · rwa [Finset.coe_insert,image_insert_eq,gi,im,union_insert]
  obtain ⟨f,hf,hinj,hreg⟩ := put Finset.univ
  exact ⟨f,fun i => hf i (Finset.mem_univ _),by simpa using hinj,by simpa using hreg⟩

/-- Regular labeled configurations are dense even when an arbitrary finite
regular subset of the vertices is held fixed. -/
theorem dense_placements {ι : Type*} [Finite ι] {V : Set Plane} (hV : V.Finite) (reg : Regular V) :
    Dense {f : ι → Plane | (∀ i, f i ∉ V) ∧ Function.Injective f ∧ Regular (V ∪ range f)} := by
  rw [dense_iff_inter_open]
  intro U op ⟨x,hx⟩
  obtain ⟨u,hu,hsub⟩ := isOpen_pi_iff'.mp op x hx
  obtain ⟨f,hf,inj,reg⟩ := place hV reg u (fun i => (hu i).1) (fun i => ⟨_,(hu i).2⟩)
  exact ⟨f,hsub (fun i _ => (hf i).1),fun i => (hf i).2,inj,reg⟩


end
end Submission.Lib.RelativeGraphBraiding.GenericShadow
