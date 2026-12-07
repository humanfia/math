-- Adapted from: here:o004
import Submission.Lib.RelativeGraphBraiding.RegularDiagram

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory Set Function AffineMap Metric
open Submission.Lib.KnotTrace (Plane)
open GraphPerturbation GenericShadow

noncomputable section

/-- Choose regular projected positions of the vertices within any prescribed
open constraints. Vertices in the fixed family keep their positions. -/
theorem relative_placements {V F : Set R3} (finite : V.Finite) (sub : F ⊆ V)
    (inj : InjOn horizontal F) (axis : (0:Plane) ∉ horizontal '' F)
    (reg : Regular (insert 0 (horizontal '' F)))
    (O : Set (V → Plane)) (op : IsOpen O) (original : (fun v : V => horizontal v) ∈ O) :
    ∃ f : R3 → Plane, (fun v : V => f v) ∈ O ∧ EqOn f horizontal F ∧ InjOn f V ∧
      (0:Plane) ∉ f '' V ∧ Regular (insert 0 (f '' V)) := by
  classical
  let J := ↥(V \ F)
  let fixed := insert (0 : Plane) (horizontal '' F)
  have fin : fixed.Finite := (((finite.subset sub).image horizontal).insert 0)
  have : Finite J := (show (V \ F).Finite from finite.sdiff).to_subtype
  let config (g : J → Plane) (x : R3) := if h : x ∈ V \ F then g ⟨x,h⟩ else horizontal x
  have cont : Continuous (fun g : J → Plane => fun v : V => config g v) := by
    apply continuous_pi
    intro v
    by_cases h : v.val ∈ V \ F
    · simpa only [config,dite_eq_left h] using (continuous_apply (⟨v.val,h⟩ : J) : Continuous (fun g : J → Plane => g ⟨v.val,h⟩))
    · simpa only [config,dite_eq_right h] using (continuous_const : Continuous (fun _ : J → Plane => horizontal v))
  let allowed := (fun g : J → Plane => fun v : V => config g v) ⁻¹' O
  have initial (x : R3) : config (fun j => horizontal j.val) x = horizontal x := by simp [config]
  have existsAllowed : allowed.Nonempty := ⟨fun j => horizontal j.val,by simpa [allowed,initial] using original⟩
  obtain ⟨g,⟨avoid,unique,regular⟩,hg⟩ := (dense_placements fin reg (ι := J)).exists_mem_open
    (op.preimage cont) existsAllowed
  let f := config g
  have moved {x : R3} (hx : x ∈ V \ F) : f x = g ⟨x,hx⟩ := dite_eq_left hx
  have stay {x : R3} (hx : x ∈ F) : f x = horizontal x := dite_eq_right (fun h => h.2 hx)
  have injective : InjOn f V := by
    intro x hx y hy eq
    by_cases fx : x ∈ F <;> by_cases fy : y ∈ F
    · exact inj fx fy ((stay fx).symm.trans (eq.trans (stay fy)))
    · have h := ((moved ⟨hy,fy⟩).symm.trans (eq.symm.trans (stay fx)))
      exact (avoid ⟨y,hy,fy⟩ (h ▸ Or.inr (mem_image_of_mem _ fx))).elim
    · have h := ((moved ⟨hx,fx⟩).symm.trans (eq.trans (stay fy)))
      exact (avoid ⟨x,hx,fx⟩ (h ▸ Or.inr (mem_image_of_mem _ fy))).elim
    · exact congrArg Subtype.val (unique ((moved ⟨hx,fx⟩).symm.trans (eq.trans (moved ⟨hy,fy⟩))))
  have equality : insert (0:Plane) (f '' V) = fixed ∪ range g := by
    ext y
    constructor
    · rintro (rfl | ⟨v,hv,rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases hvF : v ∈ F
        · exact Or.inl (Or.inr ⟨v,hvF,(stay hvF).symm⟩)
        · exact Or.inr ⟨⟨v,hv,hvF⟩,(moved ⟨hv,hvF⟩).symm⟩
    · rintro ((rfl | ⟨v,hv,rfl⟩) | ⟨j,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨v,sub hv,stay hv⟩
      · exact Or.inr ⟨j.val,j.property.1,moved j.property⟩
  refine ⟨f,hg,fun _ hv => stay hv,injective,?_,equality ▸ regular⟩
  rintro ⟨x,hx,h0⟩
  by_cases h : x ∈ F
  · exact axis ⟨x,h,(stay h).symm.trans h0⟩
  · exact avoid ⟨x,hx,h⟩ (Or.inl ((moved ⟨hx,h⟩).symm.trans h0))

/-- Embedded edge incidence is preserved by an injective map carrying each
closed segment onto the segment between its endpoint images. -/
theorem embedded_image {ι : Type*} {first last : ι → R3} (E : EmbeddedEdges first last)
    (f : R3 → R3) (inj : Injective f) (image : ∀ i, f '' segment ℝ (first i) (last i) =
      segment ℝ (f (first i)) (f (last i))) : EmbeddedEdges (f ∘ first) (f ∘ last) := by
  have preim {i j : ι} {x : R3}
      (hx : x ∈ segment ℝ (f (first i)) (f (last i)) ∩ segment ℝ (f (first j)) (f (last j))) :
      ∃ u ∈ segment ℝ (first i) (last i) ∩ segment ℝ (first j) (last j), f u = x := by
    rw [← image i,← image j] at hx
    obtain ⟨⟨u,hu,rfl⟩,v,hv,he⟩ := hx
    exact ⟨u,⟨hu,inj he ▸ hv⟩,rfl⟩
  refine ⟨fun i e => E.nondegenerate i (inj e),?_,?_⟩
  · intro i j ne x hx y hy
    obtain ⟨u,hu,rfl⟩ := preim hx
    obtain ⟨v,hv,rfl⟩ := preim hy
    exact congrArg f (E.distinct _ _ ne hu hv)
  · intro i j ne x hx
    obtain ⟨u,hu,rfl⟩ := preim hx
    obtain ⟨h,k⟩ := E.endpoints _ _ ne _ hu
    exact ⟨h.imp (congrArg f) (congrArg f), k.imp (congrArg f) (congrArg f)⟩

/-- Move a vertex horizontally while keeping its original height. -/
def putAbove (x : R3) (q : Plane) : R3 := BraidClosure.mkR3 q.1 q.2 (x 2)

theorem project_putAbove (x : R3) (q : Plane) : horizontal (putAbove x q) = q := rfl

theorem putAbove_project (x : R3) : putAbove x (horizontal x) = x := by
  ext i
  fin_cases i <;> rfl

theorem continuous_putAbove (x : R3) : Continuous (putAbove x) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  exacts [continuous_fst,continuous_snd,continuous_const]

/-- Put a spatial graph in regular projection without losing any positive edge
or moving a neighborhood of the chosen compact part of its fixed edges. -/
theorem regularize {ι : Type*} [Finite ι] {first last : ι → R3} (E : EmbeddedEdges first last)
    {F P : Set R3} (sub : F ⊆ vertices first last) (inj : InjOn horizontal F)
    (axis : (0:Plane) ∉ horizontal '' F) (reg : Regular (insert 0 (horizontal '' F)))
    (comp : IsCompact P) (near : ∀ i x, x ∈ P → x ∈ segment ℝ (first i) (last i) → first i ∈ F ∧ last i ∈ F) :
    ∃ (Φ : TopAmbientIsotopy) (U : Set R3), IsOpen U ∧ P ⊆ U ∧
      (∀ t : unitInterval, EqOn (Φ.H t) id U) ∧ (∀ t : unitInterval, EqOn (Φ.H t) id F) ∧
      (∀ t : unitInterval, ∀ i, first i ∈ F → last i ∈ F → EqOn (Φ.H t) id (segment ℝ (first i) (last i))) ∧
      (∀ i, Φ.H 1 '' segment ℝ (first i) (last i) = segment ℝ (Φ.H 1 (first i)) (Φ.H 1 (last i))) ∧
      EmbeddedEdges (Φ.H 1 ∘ first) (Φ.H 1 ∘ last) ∧ RegularDiagram (Φ.H 1 ∘ first) (Φ.H 1 ∘ last) ∧
      ∀ i, 0 < turn (horizontal (first i)) (horizontal (last i)) →
        0 < turn (horizontal (Φ.H 1 (first i))) (horizontal (Φ.H 1 (last i))) := by
  classical
  let V := vertices first last
  have finite : V.Finite := (finite_range first).union (finite_range last)
  have := finite.to_subtype
  obtain ⟨ε,hε,U,hU,cover,get⟩ := relative_graph_perturbation E comp near
  let Pos := {i // 0 < turn (horizontal (first i)) (horizontal (last i))}
  let firstV (i : ι) : V := ⟨_,first_vertex i⟩
  let lastV (i : ι) : V := ⟨_,last_vertex i⟩
  let small := ⋂ v : V, {g : V → Plane | ‖putAbove v (g v) - v.val‖ < ε}
  let signs := ⋂ i : Pos, {g : V → Plane | 0 < turn (g (firstV i)) (g (lastV i))}
  have openSmall : IsOpen small := isOpen_iInter_of_finite fun v =>
    isOpen_lt ((((continuous_putAbove v).comp (continuous_apply v)).sub continuous_const).norm) continuous_const
  have openSigns : IsOpen signs := isOpen_iInter_of_finite fun i => by
    apply isOpen_lt continuous_const
    simp only [turn_apply]
    fun_prop
  have start : (fun v : V => horizontal v) ∈ small ∩ signs := by
    constructor
    · exact mem_iInter.mpr fun v => by simpa [putAbove_project] using hε
    · exact mem_iInter.mpr fun i => i.property
  obtain ⟨f,⟨close,positive⟩,stay,unique,off,diagram⟩ :=
    relative_placements finite sub inj axis reg _ (openSmall.inter openSigns) start
  let d (x : R3) := putAbove x (f x) - x
  have le {x : R3} (hv : x ∈ V) : ‖d x‖ ≤ ε := (mem_iInter.mp close ⟨x,hv⟩).le
  have zero {x : R3} (hx : x ∈ F) : d x = 0 := by simp [d,stay hx,putAbove_project]
  obtain ⟨Φ,fix,motion⟩ := get d (fun i => ⟨le (first_vertex i),le (last_vertex i)⟩) (fun _ hx => zero hx)
  have vertex_time {x : R3} (hx : x ∈ V) (t : unitInterval) : Φ.H t x = x + (t:ℝ) • d x := by
    rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simpa only [lineMap_apply_zero] using motion t i 0 ⟨le_rfl,zero_le_one⟩
    · simpa only [lineMap_apply_one] using motion t i 1 ⟨zero_le_one,le_rfl⟩
  have vertex_final {x : R3} (hx : x ∈ V) : Φ.H 1 x = putAbove x (f x) := by
    simpa [d,add_comm] using vertex_time hx 1
  have shadow {x : R3} (hx : x ∈ V) : horizontal (Φ.H 1 x) = f x := by rw [vertex_final hx,project_putAbove]
  have direct (i : ι) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      Φ.H 1 (lineMap (first i) (last i) s) = lineMap (Φ.H 1 (first i)) (Φ.H 1 (last i)) s := by
    exact (motion 1 i s hs).trans (congrArg₂ (fun a b : R3 => lineMap a b s)
      (vertex_time (first_vertex i) 1).symm (vertex_time (last_vertex i) 1).symm)
  have images (i : ι) : Φ.H 1 '' segment ℝ (first i) (last i) = segment ℝ (Φ.H 1 (first i)) (Φ.H 1 (last i)) := by
    rw [segment_eq_image_lineMap,segment_eq_image_lineMap,image_image]
    exact image_congr (fun s hs => direct i s hs)
  have allV : vertices (Φ.H 1 ∘ first) (Φ.H 1 ∘ last) = Φ.H 1 '' V := by simp [V,vertices,image_union,range_comp]
  have allF : horizontal '' vertices (Φ.H 1 ∘ first) (Φ.H 1 ∘ last) = f '' V := by
    rw [allV,image_image]
    exact image_congr (fun _ hx => shadow hx)
  have invertible : LeftInverse (Φ.Hinv 1) (Φ.H 1) := Φ.inv_left 1
  refine ⟨Φ,U,hU,cover,fix,?_,?_,images,embedded_image E _ invertible.injective images,?_,?_⟩
  · intro t x hx
    simp [vertex_time (sub hx),zero hx]
  · intro t i hi hj x hx
    obtain ⟨s,hs,rfl⟩ := segment_eq_image_lineMap ℝ (first i) (last i) ▸ hx
    simpa only [zero hi,zero hj,smul_zero,add_zero,id_eq] using motion t i s hs
  · refine ⟨?_,allF ▸ off,?_⟩
    · rw [allV]
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
      exact congrArg (Φ.H 1) (unique hx hy ((shadow hx).symm.trans (eq.trans (shadow hy))))
    · simpa only [marks,allF] using diagram
  · intro i hi
    rw [shadow (first_vertex i),shadow (last_vertex i)]
    exact mem_iInter.mp positive ⟨i,hi⟩


end
end Submission.Lib.RelativeGraphBraiding
