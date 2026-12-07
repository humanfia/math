-- Adapted from: here:o005
import Submission.Lib.KirbyBands

namespace Submission.Lib.KirbyRealization

open LeanEval.KnotTheory Set Function
open Submission.Lib.KirbyBands
open scoped Topology

noncomputable section

/-- Rationalize a solution of rational linear equations while preserving a finite
set of strict inequalities. Normalization at one also preserves affine equations. -/
theorem rationalFunctional (S : Finset ℝ) (hS : ∀ x ∈ S, 0 < x) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ x ∈ S, 0 < f x := by
  classical
  let B := Module.Free.chooseBasis ℚ ℝ
  let E (a : ℝ) (v : Module.Free.ChooseBasisIndex ℚ ℝ → ℝ) := B.constr ℚ v a
  have hc (a : ℝ) : Continuous (E a) := by
    simp only [E, Module.Basis.constr_apply, Finsupp.sum]
    fun_prop
  let U := ⋂ x ∈ insert 1 S, {v | 0 < E x v}
  have hopen : IsOpen U :=
    isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (hc x)
  have hid : B.constr ℚ (fun i => B i) = LinearMap.id := B.constr_eq ℚ fun _ => rfl
  have hB : (fun i => B i) ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq, E, hid, LinearMap.id_apply]
    exact fun x hx => (Finset.mem_insert.mp hx).elim (fun h => h ▸ zero_lt_one) (hS x)
  have hd := DenseRange.piMap (fun _ : Module.Free.ChooseBasisIndex ℚ ℝ =>
    (Rat.denseRange_cast : DenseRange (fun x : ℚ => (x : ℝ))))
  obtain ⟨v, hv⟩ := hd.exists_mem_open hopen ⟨_, hB⟩
  let g := B.constr ℚ v
  have hcast (x : ℝ) : E x (Pi.map (fun _ (t : ℚ) => (t : ℝ)) v) = (g x : ℝ) := by
    simp only [E, g, Module.Basis.constr_apply, Finsupp.sum, Rat.cast_sum, Pi.map_apply,
      Rat.smul_def, smul_eq_mul, Rat.cast_mul]
  simp only [U, mem_iInter, mem_ofPred_eq, hcast, Rat.cast_pos] at hv
  have h1 := hv 1 (Finset.mem_insert_self ..)
  refine ⟨(g 1)⁻¹ • g, ?_, fun x hx => ?_⟩
  · change (g 1)⁻¹ * g 1 = 1
    exact inv_mul_cancel₀ h1.ne'
  · exact mul_pos (inv_pos.mpr h1) (hv x (Finset.mem_insert_of_mem hx))

/-- A rational linear map can preserve the entire order of a finite set of real parameters. -/
theorem rationalFunctional_on (S : Finset ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ StrictMonoOn f (S : Set ℝ) := by
  classical
  let D := (S.product S).filter fun p => p.1 < p.2
  let A := D.image fun p => p.2 - p.1
  have ha : ∀ x ∈ A, 0 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact sub_pos.mpr (Finset.mem_filter.mp hp).2
  obtain ⟨f, hf, ht⟩ := rationalFunctional A ha
  refine ⟨f, hf, fun a ha b hb hab => ?_⟩
  have h : (a,b) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, hab⟩
  simpa only [map_sub, sub_pos] using ht _ (Finset.mem_image_of_mem _ h)

private def qEdge (e : Edge) (u : ℚ) : Point := (1-u) • e.1 + u • e.2
private def rEdge (e : Edge) (u : ℝ) : R3 := (1-u) • realPoint e.1 + u • realPoint e.2

private theorem cast_qEdge (e : Edge) (s : ℚ) : realPoint (qEdge e s) = rEdge e s := by
  ext k
  change (((1-s) * e.1 k + s * e.2 k : ℚ) : ℝ) = (1-s) * (e.1 k : ℝ) + s * (e.2 k : ℝ)
  push_cast
  rfl

private theorem rationalize_rEdge (f : ℝ →ₗ[ℚ] ℚ) (hf : f 1 = 1) (e : Edge) (s : ℝ) (k : Fin 3) :
    f (rEdge e s k) = qEdge e (f s) k := by
  have h (a : ℚ) (x : ℝ) : f (x * a) = f x * a := by
    simpa only [Rat.smul_def, smul_eq_mul, Rat.cast_id, mul_comm] using f.map_smul a x
  change f ((1-s) * (e.1 k : ℝ) + s * (e.2 k : ℝ)) = (1-f s) * e.1 k + f s * e.2 k
  rw [map_add, h, h, map_sub, hf]

private theorem real_edge_injective {p : Loop} (hp : Simple p)
    (i j : Fin (edges p).length) (u v : ℝ) (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1)
    (he : rEdge (edges p)[i] u = rEdge (edges p)[j] v) : i = j ∧ u = v := by
  classical
  let S : Finset ℝ := {0,1,u,v}
  obtain ⟨f,hf,hm⟩ := rationalFunctional_on S
  have h0 : (0 : ℝ) ∈ (S : Set ℝ) := by simp [S]
  have h1 : (1 : ℝ) ∈ (S : Set ℝ) := by simp [S]
  have huS : u ∈ (S : Set ℝ) := by simp [S]
  have hvS : v ∈ (S : Set ℝ) := by simp [S]
  have hI {s : ℝ} (hs : s ∈ (S : Set ℝ)) (h : s ∈ Ico 0 1) : f s ∈ Ico 0 1 :=
    ⟨by simpa only [map_zero] using hm.monotoneOn h0 hs h.1,
     by simpa only [hf] using hm hs h1 h.2⟩
  have hq : qEdge (edges p)[i] (f u) = qEdge (edges p)[j] (f v) := by
    funext k
    rw [← rationalize_rEdge f hf, ← rationalize_rEdge f hf, he]
  obtain ⟨hij,huv⟩ := hp.2 i j _ _ (hI huS hu) (hI hvS hv) hq
  exact ⟨hij, hm.injOn huS hvS huv⟩

private theorem length_edges (p : Loop) : (edges p).length = p.length := by
  delta edges
  simp

private theorem curve_rEdge {p : Loop} {t : ℝ} (ht : t ∈ Ico 0 (p.length : ℝ)) :
    plCurve (p.map realPoint) t =
      rEdge ((edges p)[⌊t⌋₊]'(by rw [length_edges]; exact (Nat.floor_lt ht.1).mpr ht.2))
        (t - ⌊t⌋₊) := by
  have hn : (0 : ℝ) < p.length := ht.1.trans_lt ht.2
  have hz := Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hn.le, (div_lt_one hn).mpr ht.2⟩
  have hi := (Nat.floor_lt ht.1).mpr ht.2
  have hlen : p.length ≠ 0 := by exact_mod_cast hn.ne'
  delta plCurve edges
  simp [rEdge, hlen, hz, Int.floor_toNat, Nat.mod_eq_of_lt hi,
    List.getElem_zip, List.getElem_rotate]

/-- The rational half-open edge condition in a Kirby certificate is equivalent to the
simplicity of the frozen real polygon parametrization, including at its closing edge. -/
theorem simple_iff_rationalSimple {P : PLKnot} {p : Loop}
    (hP : P.vertices = p.map realPoint) : P.IsSimple ↔ Simple p := by
  have hn : P.vertices.length = p.length := by simp [hP]
  have hi {t : ℝ} (ht : t ∈ Ico 0 (p.length : ℝ)) : ⌊t⌋₊ < (edges p).length := by
    rw [length_edges]
    exact (Nat.floor_lt ht.1).mpr ht.2
  have hfrac {t : ℝ} (ht : 0 ≤ t) : t - ⌊t⌋₊ ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht), by linarith only [Nat.lt_floor_add_one t]⟩
  constructor
  · intro h
    refine ⟨hn ▸ P.three_le, fun i j u v hu hv he => ?_⟩
    have htime (k : Fin (edges p).length) {s : ℚ} (hs : s ∈ Ico 0 1) :
        (k.val : ℝ) + s ∈ Ico 0 (p.length : ℝ) := by
      have hk : k.val < p.length := length_edges p ▸ k.isLt
      have hk' : (k.val : ℝ) + 1 ≤ p.length := by exact_mod_cast Nat.succ_le_of_lt hk
      have hs' : (s : ℝ) < 1 := by exact_mod_cast hs.2
      exact ⟨add_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hs.1), by linarith only [hs', hk']⟩
    have hfloor (k : Fin (edges p).length) {s : ℚ} (hs : s ∈ Ico 0 1) :
        ⌊(k.val : ℝ) + s⌋₊ = k.val :=
      (Nat.floor_eq_iff (htime k hs).1).mpr ⟨le_add_of_nonneg_right (by exact_mod_cast hs.1),
        add_lt_add_right (show (s : ℝ) < 1 by exact_mod_cast hs.2) _⟩
    have heq := congrArg realPoint (show qEdge (edges p)[i] u = qEdge (edges p)[j] v from he)
    rw [cast_qEdge, cast_qEdge] at heq
    have huv : (i.val : ℝ) + u = j.val + v := by
      apply h _ _ (hn ▸ htime i hu) (hn ▸ htime j hv)
      rw [hP, curve_rEdge (htime i hu), curve_rEdge (htime j hv)]
      simpa only [hfloor i hu, hfloor j hv, add_sub_cancel_left, Fin.getElem_fin] using heq
    have hij : i = j := Fin.ext ((hfloor i hu).symm.trans ((congrArg Nat.floor huv).trans (hfloor j hv)))
    subst j
    exact ⟨rfl, by exact_mod_cast add_left_cancel huv⟩
  · intro h s t hs ht he
    rw [hn] at hs ht
    rw [hP, curve_rEdge hs, curve_rEdge ht] at he
    obtain ⟨hij,huv⟩ := real_edge_injective h ⟨_,hi hs⟩ ⟨_,hi ht⟩ _ _
      (hfrac hs.1) (hfrac ht.1) he
    have hst : ⌊s⌋₊ = ⌊t⌋₊ := congrArg Fin.val hij
    rwa [hst, sub_left_inj] at huv

/-- A completed rational Kirby reduction has a simple real polygon as endpoint. -/
theorem simple_of_reduces {d : Diagram} {P : PLKnot} (h : Reduces d P) : P.IsSimple := by
  obtain ⟨hd, last, survivor, finalKnot, moves, cancel, iso, hvert⟩ := h
  have hlast : last.Valid := by
    induction moves with
    | refl => exact hd
    | tail _ h _ => exact h.2
  have hs : Simple survivor := by
    rcases cancel with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hlast.2.2.1
    · exact hlast.2.1
  apply (simple_iff_rationalSimple hvert.symm).mpr
  induction iso with
  | refl => exact hs
  | tail _ h _ => exact h.2

/-- Interpret rational Cartesian coordinates over the reals. -/
def castCoordinates {κ : Type*} (p : κ → ℚ) : κ → ℝ := fun k => p k

theorem cast_mem_convexHull {κ : Type*} {A : Set (κ → ℚ)} {p : κ → ℚ}
    (hp : p ∈ convexHull ℚ A) : castCoordinates p ∈ convexHull ℝ (castCoordinates '' A) := by
  obtain ⟨ι, _, w, v, hw, hsum, hv, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hp
  apply mem_convexHull_of_exists_fintype (fun i => (w i : ℝ)) (fun i => castCoordinates (v i))
    (fun i => by exact_mod_cast hw i) (by exact_mod_cast hsum) (fun i => mem_image_of_mem _ (hv i))
  ext k
  simp [castCoordinates, Finset.sum_apply, Pi.smul_apply]

/-- The inequalities needed to rationalize membership in one convex hull are just
the signs of the weights in a chosen finite barycentric representation. -/
private theorem rationalize_hull {κ : Type*} {A : Set (κ → ℚ)} {x : κ → ℝ}
    (hx : x ∈ convexHull ℝ (castCoordinates '' A)) :
    ∃ S : Finset ℝ, (∀ a ∈ S, 0 ≤ a) ∧
      ∀ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 → (∀ a ∈ S, 0 ≤ f a) → (fun k => f (x k)) ∈ convexHull ℚ A := by
  classical
  obtain ⟨ι, _, w, v, hw, hsum, hv, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose z hz hcast using hv
  let S := Finset.univ.image w
  refine ⟨S, ?_, fun f hf hn => ?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hw i
  · apply mem_convexHull_of_exists_fintype (fun i => f (w i)) z
      (fun i => hn _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (by rw [← map_sum, hsum, hf])
      hz
    ext k
    have hmul (r : ℝ) (q : ℚ) : f (r * q) = f r * q := by
      simpa only [Rat.smul_def, smul_eq_mul, Rat.cast_id, mul_comm] using f.map_smul q r
    simp [Finset.sum_apply, Pi.smul_apply, ← hcast, castCoordinates, hmul]

/-- Disjoint rational convex hulls remain disjoint in real space. This applies to
an edge, a triangle, or a patch of the graph of a Kirby slide. -/
theorem disjoint_cast_convexHulls_iff {κ : Type*} (A B : Set (κ → ℚ)) :
    Disjoint (convexHull ℝ (castCoordinates '' A)) (convexHull ℝ (castCoordinates '' B)) ↔
      Disjoint (convexHull ℚ A) (convexHull ℚ B) := by
  classical
  simp only [Set.disjoint_left]
  constructor
  · intro h p hA hB
    exact h (cast_mem_convexHull hA) (cast_mem_convexHull hB)
  · intro hd x hxA hxB
    obtain ⟨S,hS,hs⟩ := rationalize_hull hxA
    obtain ⟨T,hT,ht⟩ := rationalize_hull hxB
    let U := insert 0 (S ∪ T)
    obtain ⟨f,hf,hm⟩ := rationalFunctional_on U
    have h0 : (0 : ℝ) ∈ U := Finset.mem_insert_self ..
    apply hd (hs f hf (fun a ha => ?_)) (ht f hf (fun a ha => ?_))
    · simpa only [map_zero] using hm.monotoneOn h0
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)) (hS a ha)
    · simpa only [map_zero] using hm.monotoneOn h0
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha)) (hT a ha)

end
end Submission.Lib.KirbyRealization
