import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Graphs

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open LeanEval.KnotTheory Set Filter Topology Function Submission.Lib.GridReturnMarks
open scoped unitInterval

noncomputable section

def returnSet {n} (x : Fin n → ℝ) (a b : ℝ) : Set R3 :=
  ⋃ i, segment ℝ (xyz (x i) 0 b) (xyz (x i) 100 b) ∪
    segment ℝ (xyz (x i) 100 b) (xyz (x i) 100 a) ∪ segment ℝ (xyz (x i) 100 a) (xyz (x i) 0 a)

theorem returnSet_eq {n} (x : Fin n → Clock) (a b : Clock) (t : I) :
    edgeUnion (returns x a b) t = returnSet (fun i => x i t) (a t) (b t) := by
  ext z
  have sec (y d y' d' : Clock) : edgeUnion (sectionEdges x y d y' d') t =
      ⋃ i, segment ℝ (xyz (x i t) (y t) (d t)) (xyz (x i t) (y' t) (d' t)) := by
    ext v
    simp only [edgeUnion,sectionEdges,mem_iUnion,mem_sheets]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩; exact ⟨i,h⟩
    · rintro ⟨i,h⟩; exact ⟨_,⟨i,rfl⟩,h⟩
  simp only [returns,edgeUnion_add,sec,returnSet,mem_union,mem_iUnion,exists_or]
  rfl

def closedFront {n} (x : Fin n → ℝ) (a b : ℝ) (S : Set R3) : MarkedCarrier (Fin n × Fin 3) where
  carrier := S ∪ returnSet x a b
  mark k := xyz (x k.1) (100 * quarter k.2) b

theorem stripMotion {n} {a b : Clock} {x : Fin n → Clock} {A B : Multiset Track}
    (P : Strip a b A B) (lo : A = ports x a) (hi : B = ports x b)
    (lt : ∀ t, a t < b t) (ca : Continuous a) (cb : Continuous b) (cx : ∀ i, Continuous (x i))
    (ix : ∀ t, Injective fun i => x i t) :
    VertexMotion (closedFront (fun i => x i 0) (a 0) (b 0) (edgeUnion P.edges 0))
      (closedFront (fun i => x i 1) (a 1) (b 1) (edgeUnion P.edges 1)) := by
  subst A; subst B
  simpa only [markedStrip,closedFront,returnSet_eq] using close_strip P lt ca cb cx ix

/-- Distinct configurations over a compact parameter interval stay distinct
when compared to a nearby graph by straight interpolation. -/
theorem nearby_safe {n : ℕ} {l r : ℝ} (F : I → Plot (Fin n))
    (cont : ∀ i, Continuous (fun p : I × Icc l r => F p.1 i p.2))
    (inj : ∀ t s, s ∈ Icc l r → Injective (fun i => F t i s)) (v : I) :
    ∀ᶠ u in 𝓝 v, ∀ s ∈ Icc l r, ∀ t : I, Injective fun i => planeBlend (F v i s) (F u i s) t := by
  classical
  let pt (i : Fin n) (p : I × Icc l r × I) := planeBlend (F v i p.2.1) (F p.1 i p.2.1) p.2.2
  have hc i : Continuous (pt i) := by
    have h := (cont i).comp (show Continuous (fun p : I × Icc l r × I => (v,p.2.1)) by fun_prop)
    have k := (cont i).comp (show Continuous (fun p : I × Icc l r × I => (p.1,p.2.1)) by fun_prop)
    dsimp only [Function.comp_def] at h k
    unfold pt planeBlend blend
    have a := h.fst
    have b := h.snd
    have c := k.fst
    have d := k.snd
    fun_prop
  have pair (i j : Fin n) : ∀ᶠ u in 𝓝 v, ∀ s : Icc l r, ∀ t : I, pt i (u,s,t) = pt j (u,s,t) → i = j := by
    by_cases he : i = j
    · exact .of_forall (fun _ _ _ _ => he)
    let T := {p | pt i p = pt j p}
    have hcl := isClosedMap_fst_of_compactSpace T (isClosed_eq (hc i) (hc j))
    have hv : v ∈ (Prod.fst '' T)ᶜ := by
      rintro ⟨⟨u,s,t⟩,hh,eq⟩
      change u = v at eq
      subst u
      have eq : F v i s = F v j s := by simpa [T,pt] using hh
      exact he (inj _ _ s.2 eq)
    filter_upwards [hcl.isOpen_compl.mem_nhds hv] with u hu s t eq
    exact (hu ⟨(u,s,t),eq,rfl⟩).elim
  filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (pair i)]
    with u hu s hs t i j h
  exact hu i j ⟨s,hs⟩ t h

/-- A continuous family of polygonal graphs gives a chain of vertex motions.
The subdivision need only be fixed when comparing two nearby graphs. -/
theorem graph_deformation {n} {l r : ℝ} (lr : l < r) (F : I → Plot (Fin n)) (D : I → ℝ → ℝ)
    (x : Fin n → ℝ) (p : Equiv.Perm (Fin n)) (ix : Injective x)
    (entry : ∀ v i, F v i l = (x i,0)) (exit : ∀ v i, F v i r = (x (p i),0))
    (pf : ∀ v, PlotPL (F v)) (pd : ∀ v, PL (D v)) (md : ∀ v, StrictMonoOn (D v) (Icc l r))
    (height : ∀ v i s, s ∈ Icc l r → (F v i s).2 < 100)
    (cont : ∀ i, Continuous (fun z : I × Icc l r => F z.1 i z.2))
    (inj : ∀ v s, s ∈ Icc l r → Injective (fun i => F v i s)) :
    let A v := closedFront x (D v l) (D v r) (graph (F v) (D v) l r)
    Relation.EqvGen VertexMotion (A 0) (A 1) := by
  intro A
  let value v := Quot.mk VertexMotion (A v)
  have loc : IsLocallyConstant value := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro v
    filter_upwards [nearby_safe F cont inj v] with u hu
    apply Eq.symm
    apply Quot.sound
    obtain ⟨P,h₀,h₁⟩ := interpolate_graphs (F v) (F u) (D v) (D u) l r lr
      (pf _) (pf _) (pd _) (pd _) (md _) (md _) (height _) (height _) hu
    let d s (t : I) := blend (D v s) (D u s) t
    have lt (t : I) : d l t < d r t := by
      have h (k) := md k (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
      by_cases he : (t:ℝ) = 1
      · simpa [d,he] using h u
      exact blend_lt (h v) (h u).le ⟨t.2.1,lt_of_le_of_ne t.2.2 he⟩
    have clo := stripMotion (x := fun i _ => x i) P (by simp [page,entry,atPage,ports])
      (by
        simp only [page,exit,planeBlend_self,atPage,ports]
        exact sheets_reindex p (fun i (t : I) => xyz (x i) 0 (d r t))) lt (by dsimp [d,blend]; fun_prop)
      (by dsimp [d,blend]; fun_prop) (fun _ => continuous_const) (fun _ => ix)
    simpa [A,h₀,h₁,d] using clo
  exact Quot.eqvGen_exact (loc.apply_eq_of_preconnectedSpace 0 1)

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
