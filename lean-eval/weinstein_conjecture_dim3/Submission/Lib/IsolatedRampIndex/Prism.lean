-- Adapted from: here:o060
import Submission.Lib.ModTwoCompactSupports.Excision
import Submission.Lib.ModTwoRectangleHomology.RelativeBox

/-! # Relative homotopies of finite-dimensional continuation blocks -/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.Prism

open Set
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoCompactSupports (map_carried)
open Submission.Lib.ModTwoRectangleHomology.ReducedChains (fill_contractible weight weight_naturality)
open Submission.Lib.ModTwoRectangleHomology.BoxShell (pairCycles pairBounds)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev ends (X : Type*) [TopologicalSpace X] (n : ℕ) : Chains X n →ₗ[F] Chains (unitInterval × X) n :=
  inducedChain ((ContinuousMap.const X (1 : unitInterval)).prodMk (.id X)) n -
  inducedChain ((ContinuousMap.const X (0 : unitInterval)).prodMk (.id X)) n

private abbrev lift (f : C(X,Y)) : C(unitInterval × X,unitInterval × Y) :=
  (ContinuousMap.id unitInterval).prodMap f

private theorem map_ends (f : C(X,Y)) (n : ℕ) (z : Chains X n) :
    inducedChain (lift f) n (ends X n z) = ends Y n (inducedChain f n z) := by
  simp only [ends, LinearMap.sub_apply, map_sub]
  congr 1 <;> change ((inducedChain _ _).comp (inducedChain _ _)) z = ((inducedChain _ _).comp (inducedChain _ _)) z <;>
    rw [← inducedChain_comp, ← inducedChain_comp] <;> rfl

private theorem bd_ends (n : ℕ) (z : Chains X (n+1)) :
    bd _ n (ends X (n+1) z) = ends X n (bd X n z) := by
  simp only [ends, LinearMap.sub_apply, map_sub, inducedChain_boundary]

private abbrev model (n : ℕ) := Chains (unitInterval × Simplex n) (n+1)

private def op {n : ℕ} (u : model n) (X : Type*) [TopologicalSpace X] :
    Chains X n →ₗ[F] Chains (unitInterval × X) (n+1) :=
  chainLift X n (fun σ => inducedChain (lift σ) (n+1) u)

private theorem op_simplex {n : ℕ} (u : model n) (σ : SingularSimplex X n) :
    op u X (simplexChain X n σ) = inducedChain (lift σ) (n+1) u :=
  chainLift_simplex ..

private theorem map_op {n : ℕ} (u : model n) (f : C(X,Y)) (z : Chains X n) :
    inducedChain (lift f) (n+1) (op u X z) = op u Y (inducedChain f n z) := by
  refine LinearMap.congr_fun (chainMap_ext X n
    (f := (inducedChain (lift f) (n+1)).comp (op u X)) (g := (op u Y).comp (inducedChain f n)) ?_) z
  intro σ
  simp only [LinearMap.comp_apply, op_simplex, inducedChain_simplex]
  rw [show lift (f.comp σ) = (lift f).comp (lift σ) from rfl, inducedChain_comp]
  rfl

private theorem op_carried {n : ℕ} (u : model n) {S : Set X} {z : Chains X n}
    (hz : z ∈ carried S n) : op u X z ∈ carried {q | q.2 ∈ S} (n+1) := by
  rw [← range_induced_subtype] at hz
  obtain ⟨b,rfl⟩ := hz
  rw [← map_op]
  exact map_carried _ (U := univ) (fun x _ => x.2.property) (fun _ _ _ => mem_univ _)

private abbrev standard (n : ℕ) := simplexChain (Simplex n) n (.id _)

private theorem push_standard (n : ℕ) (σ : SingularSimplex X n) :
    inducedChain σ n (standard n) = simplexChain X n σ := by
  rw [inducedChain_simplex]
  rfl

private theorem prism_contractible (n : ℕ) : ContractibleSpace (unitInterval × Simplex n) := by
  let : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let : ContractibleSpace (Simplex n) := (SimplexSet.convex ℝ _).contractibleSpace
    ⟨(stdVertices n 0).val,(stdVertices n 0).property⟩
  infer_instance

/-- Compatibility on the boundary of the next standard simplex. -/
private def fits {n : ℕ} (u : model n) : Prop :=
  let z := bd _ n (standard (n+1))
  bd _ n (op u _ z) = ends _ n z

private theorem first : ∃ u : model 0, fits u := by
  let := prism_contractible 0
  have hw : weight _ 0 (ends (Simplex 0) 0 (standard 0)) = 0 := by
    simp only [ends, LinearMap.sub_apply, map_sub, weight_naturality, sub_self]
  obtain ⟨u,hu⟩ := Submission.Lib.ModTwoRectangleHomology.ReducedChains.fill_reduced_zero_contractible
    (ends (Simplex 0) 0 (standard 0)) hw
  refine ⟨u, ?_⟩
  have h {W : Type} [TopologicalSpace W] (z : Chains W 0) : bd _ 0 (op u W z) = ends W 0 z := by
    refine LinearMap.congr_fun (chainMap_ext W 0 (f := (bd _ 0).comp (op u W)) (g := ends W 0) ?_) z
    intro σ
    change bd _ 0 (op u W (simplexChain W 0 σ)) = ends W 0 (simplexChain W 0 σ)
    rw [op_simplex, ← inducedChain_boundary, hu, map_ends, push_standard]
  exact h (W := Simplex 1) (bd (Simplex 1) 0 (standard 1))

private theorem next_model {n : ℕ} (u : model n) (hu : fits u) :
    ∃ v : model (n+1), bd _ (n+1) v =
      ends _ (n+1) (standard (n+1)) - op u _ (bd _ n (standard (n+1))) := by
  let := prism_contractible (n+1)
  apply fill_contractible n
  rw [map_sub, bd_ends, hu, sub_self]

private theorem bd_op {n : ℕ} {u : model n} {v : model (n+1)}
    (hv : bd _ (n+1) v = ends _ (n+1) (standard (n+1)) - op u _ (bd _ n (standard (n+1))))
    (z : Chains X (n+1)) : bd _ (n+1) (op v X z) = ends X (n+1) z - op u X (bd X n z) := by
  refine LinearMap.congr_fun (chainMap_ext X (n+1)
    (f := (bd _ (n+1)).comp (op v X))
    (g := ends X (n+1) - (op u X).comp (bd X n)) ?_) z
  intro σ
  change bd _ (n+1) (op v X (simplexChain X (n+1) σ)) =
    ends X (n+1) (simplexChain X (n+1) σ) - op u X (bd X n (simplexChain X (n+1) σ))
  rw [op_simplex, ← inducedChain_boundary, hv, map_sub, map_ends, map_op, inducedChain_boundary,
    push_standard]

private theorem exists_model (n : ℕ) : ∃ u : model n, fits u := by
  induction n with
  | zero => exact first
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := next_model u hu
    exact ⟨v, by simpa only [fits, Submission.Lib.RelativeModTwoChains.bd_bd, map_zero, sub_zero]
      using bd_op hv (bd _ (n+1) (standard (n+2)))⟩

/-- Throughout a homotopy of pairs the difference of the endpoint images of
a relative cycle bounds inside the target pair. The filling stays in U' and
the unfilled boundary stays in A'. -/
theorem relative_homotopy {f g : C(X,Y)} (H : f.Homotopy g)
    {U A : Set X} {U' A' : Set Y} (hU : ∀ t x, x ∈ U → H (t,x) ∈ U')
    (hA : ∀ t x, x ∈ A → H (t,x) ∈ A')
    {n : ℕ} {z : Chains X (n+1)} (hz : z ∈ pairCycles U A (n+1)) :
    inducedChain g (n+1) z - inducedChain f (n+1) z ∈ pairBounds U' A' (n+1) := by
  obtain ⟨u,hu⟩ := exists_model n
  obtain ⟨v,hv⟩ := next_model u hu
  let T : C(unitInterval × X,Y) := H.toContinuousMap
  have hT (t : unitInterval) : T.comp ((ContinuousMap.const X t).prodMk (.id X)) = H.curry t := rfl
  have he : inducedChain T (n+1) (ends X (n+1) z) =
      inducedChain g (n+1) z - inducedChain f (n+1) z := by
    simp only [ends, LinearMap.sub_apply, map_sub]
    congr 1 <;> change ((inducedChain _ _).comp (inducedChain _ _)) z = _ <;>
      rw [← inducedChain_comp, hT] <;> simp
  have fill := map_carried T (U := {p | p.2 ∈ U}) (fun p h => hU p.1 p.2 h)
    (op_carried v hz.1)
  have rem := map_carried T (U := {p | p.2 ∈ A}) (fun p h => hA p.1 p.2 h)
    (op_carried u hz.2)
  refine Submodule.mem_sup.mpr ⟨_,⟨_,fill,rfl⟩,_,rem,?_⟩
  change bd Y (n+1) (inducedChain T _ (op v X z)) + inducedChain T _ (op u X (bd X n z)) = _
  rw [← inducedChain_boundary, bd_op hv, map_sub, sub_add_cancel, he]

/-- Detecting an index-pair class with one continuation map suffices for any
map homotopic to it through maps preserving the exit. -/
theorem transport_class {f g : C(X,Y)} (H : f.Homotopy g) {K : Set X} {L : Set Y}
    (he : ∀ t x, x ∈ Kᶜ → H (t,x) ∈ Lᶜ) {n : ℕ} {z : Chains X (n+1)}
    (hz : bd X n z ∈ carried Kᶜ n) {w : Chains Y (n+1)}
    (hw : inducedChain f (n+1) z - w ∈ relBoundaries L (n+1)) :
    inducedChain g (n+1) z - w ∈ relBoundaries L (n+1) := by
  have h := relative_homotopy H (U := univ) (U' := univ) (fun _ _ _ => trivial) he
    (z := z) ⟨fun _ _ _ => trivial, hz⟩
  obtain ⟨_,⟨b,_,rfl⟩,c,hc,hbc⟩ := Submodule.mem_sup.mp h
  have hc' : c ∈ relBoundaries L (n+1) :=
    (le_sup_right : carried Lᶜ (n+1) ≤ relBoundaries L (n+1)) hc
  have hb : bd Y (n+1) b ∈ relBoundaries L (n+1) :=
    (le_sup_left : (bd Y (n+1)).range ≤ relBoundaries L (n+1)) ⟨b,rfl⟩
  have hgf := (relBoundaries L (n+1)).add_mem hb hc'
  rw [show bd Y (n+1) b + c = _ from hbc] at hgf
  simpa only [sub_add_sub_cancel] using (relBoundaries L (n+1)).add_mem hgf hw

private theorem map_bounds (f : C(X,Y)) {U A : Set X} {U' A' : Set Y}
    (hU : MapsTo f U U') (hA : MapsTo f A A') {n : ℕ} {z : Chains X n}
    (hz : z ∈ pairBounds U A n) : inducedChain f n z ∈ pairBounds U' A' n := by
  obtain ⟨_,⟨b,hb,rfl⟩,c,hc,rfl⟩ := Submodule.mem_sup.mp hz
  change inducedChain f n (bd X n b + c) ∈ _
  rw [map_add, inducedChain_boundary]
  exact Submodule.add_mem_sup ⟨_,map_carried f hU hb,rfl⟩ (map_carried f hA hc)

/-- A deformation of one pair through itself onto a second pair transfers
vanishing of local relative homology in the specified degree. -/
theorem exact_of_retraction (p : C(X,Y)) (i : C(Y,X)) {U A : Set X} {V B : Set Y}
    (hpU : MapsTo p U V) (hpA : MapsTo p A B) (hiU : MapsTo i V U) (hiA : MapsTo i B A)
    (H : (ContinuousMap.id X).Homotopy (i.comp p))
    (hU : ∀ t x, x ∈ U → H (t,x) ∈ U) (hA : ∀ t x, x ∈ A → H (t,x) ∈ A)
    (n : ℕ) (hexact : pairCycles V B (n+1) ≤ pairBounds V B (n+1)) :
    pairCycles U A (n+1) ≤ pairBounds U A (n+1) := by
  intro z hz
  have hpz : inducedChain p (n+1) z ∈ pairCycles V B (n+1) := by
    refine ⟨map_carried p hpU hz.1, ?_⟩
    change bd Y n (inducedChain p (n+1) z) ∈ carried B n
    rw [← inducedChain_boundary]
    exact map_carried p hpA hz.2
  have h := relative_homotopy H hU hA hz
  rw [Submission.Lib.ModTwoRectangleHomology.ReducedChains.induced_id, inducedChain_comp] at h
  have h' := map_bounds i hiU hiA (hexact hpz)
  simpa only [LinearMap.comp_apply, sub_sub_cancel] using (pairBounds U A (n+1)).sub_mem h' h

/-- The local pair of a standard hyperbolic block has homology only in the
number of unstable coordinates. Contracting the stable factor preserves the
entire negative exit shell throughout. -/
theorem hyperbolic_block {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : Submission.Lib.ModTwoRectangleHomology.BoxShell.Box ι)
    (S : Set W) (hS : Convex ℝ S) {w : W} (hw : w ∈ S) (n : ℕ) (hn : n+1 ≠ Fintype.card ι) :
    pairCycles (B.domain ×ˢ S) (B.shell Finset.univ ×ˢ S) (n+1) ≤
      pairBounds (B.domain ×ˢ S) (B.shell Finset.univ ×ˢ S) (n+1) := by
  let p : C((ι → ℝ) × W,ι → ℝ) := ContinuousMap.fst
  let i : C(ι → ℝ,(ι → ℝ) × W) := (ContinuousMap.id _).prodMk (.const _ w)
  let H : (ContinuousMap.id _).Homotopy (i.comp p) := {
    toFun := fun z => (z.2.1, (1 - (z.1 : ℝ)) • z.2.2 + (z.1 : ℝ) • w)
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => by simp
    map_one_left := fun _ => by simp; rfl }
  have hmem (t : unitInterval) (y : W) (hy : y ∈ S) : (1 - (t : ℝ)) • y + (t : ℝ) • w ∈ S :=
    hS hy hw (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  exact exact_of_retraction p i (U := B.domain ×ˢ S) (A := B.shell Finset.univ ×ˢ S)
    (V := B.domain) (B := B.shell Finset.univ) (fun _ hx => hx.1) (fun _ hx => hx.1)
    (fun _ hx => ⟨hx,hw⟩) (fun _ hx => ⟨hx,hw⟩) H
    (fun t _ hx => ⟨hx.1,hmem t _ hx.2⟩) (fun t _ hx => ⟨hx.1,hmem t _ hx.2⟩)
    n (B.relative_exact _ hn)

end Submission.Lib.IsolatedRampIndex.Prism
