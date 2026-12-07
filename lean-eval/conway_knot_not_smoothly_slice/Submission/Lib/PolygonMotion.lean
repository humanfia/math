-- Adapted from: here:o001
import Submission.Lib.KnotMotion

open Function Filter Set Metric
open LeanEval.KnotTheory
open Submission.Lib.KnotMotion
open scoped Topology unitInterval

namespace Submission.Lib.PolygonMotion

def vertex (P : PLKnot) (k : ℤ) : R3 :=
  P.vertices.getD ((k % (P.vertices.length : ℤ)).toNat) 0

noncomputable def edgeVelocity (P : PLKnot) (k : ℤ) : R3 :=
  vertex P (k+1) - vertex P k

/-- Interpolation at an arbitrary real time in terms of two consecutive integer vertices. -/
theorem pl_floor (P : PLKnot) (s : ℝ) :
    plCurve P.vertices s = vertex P ⌊s⌋ + Int.fract s • edgeVelocity P ⌊s⌋ := by
  let n := P.vertices.length
  have hn : 0 < n := by dsimp [n]; have := P.three_le; omega
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  let k := ⌊s⌋ % (n : ℤ)
  have hk0 : 0 ≤ k := Int.emod_nonneg _ hn'.ne'
  have hkN : k < n := Int.emod_lt_of_pos _ hn'
  let q := (n : ℤ) * ⌊s / n⌋
  have hq : ⌊s⌋ - q = k := by
    rw [show q = (n : ℤ) * (⌊s⌋ / n) by simp [q, Int.floor_div_natCast]]
    exact (Int.emod_def ..).symm
  have hfloor : ⌊s - (n : ℝ) * ⌊s / n⌋⌋ = k := by
    rw [show (n : ℝ) * ⌊s / n⌋ = (q : ℝ) by simp [q], Int.floor_sub_intCast, hq]
  have hα : s - (n : ℝ) * ⌊s/n⌋ - (k.toNat : ℝ) = Int.fract s := by
    have he : (⌊s⌋ : ℝ) - q = k := by exact_mod_cast hq
    rw [Int.fract, show (k.toNat : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg hk0]
    dsimp [q] at he
    push_cast at he
    linarith
  have hnext : ((⌊s⌋ + 1) % (n : ℤ)).toNat = (k.toNat + 1) % n := by
    have he : (⌊s⌋ + 1) % (n : ℤ) = (k+1) % n := (Int.emod_add_emod ..).symm
    rw [he]
    have hcast : ((k.toNat + 1 : ℕ) : ℤ) = k + 1 := by simp [Int.toNat_of_nonneg hk0]
    rw [← hcast, ← Int.natCast_emod, Int.toNat_natCast]
  have hk : k.toNat < n := by omega
  delta plCurve
  rw [dite_eq_right hn.ne']
  dsimp only [edgeVelocity, vertex]
  dsimp only [n] at hfloor hα hnext hk hn
  simp only [hfloor, hα, show ⌊s⌋ % (P.vertices.length : ℤ) = k from rfl, hnext, Nat.mod_eq_of_lt hk,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (Nat.mod_lt _ hn),
    Option.getD_some]
  module

theorem pl_edge (P : PLKnot) (i : ℤ) (s : ℝ) (hs : s ∈ Icc (i : ℝ) (i+1)) :
    plCurve P.vertices s = vertex P i + (s-i) • edgeVelocity P i := by
  rw [pl_floor]
  rcases hs.2.lt_or_eq with h | rfl
  · rw [show ⌊s⌋ = i from Int.floor_eq_iff.mpr ⟨hs.1,h⟩, Int.fract]
    rw [show ⌊s⌋ = i from Int.floor_eq_iff.mpr ⟨hs.1,h⟩]
  · rw [show (i : ℝ)+1 = (i+1 : ℤ) by norm_cast]
    simp [edgeVelocity]

theorem pl_periodic (P : PLKnot) : Periodic (plCurve P.vertices) (P.vertices.length : ℝ) := by
  intro x
  rw [pl_floor, pl_floor]
  simp only [Int.floor_add_natCast, Int.fract_add_natCast, edgeVelocity, vertex]
  rw [add_right_comm ⌊x⌋ (P.vertices.length : ℤ) 1]
  simp

/-- Injectivity of a periodic function on its standard fundamental domain extends to every
half-open fundamental interval. -/
theorem injOn_shift {f : ℝ → R3} {p : ℝ} (hp : 0 < p) (hper : Periodic f p)
    (hi : InjOn f (Ico 0 p)) (a : ℝ) : InjOn f (Ico a (a+p)) := by
  let : Fact (0 < p) := ⟨hp⟩
  have hinj : Injective hper.lift := by
    intro x y he
    let e := AddCircle.equivIco p 0
    have hx : ((e x : ℝ) : AddCircle p) = x := AddCircle.coe_equivIco
    have hy : ((e y : ℝ) : AddCircle p) = y := AddCircle.coe_equivIco
    rw [← hx, ← hy] at he
    exact e.injective (Subtype.ext (hi (by simpa using (e x).2) (by simpa using (e y).2) he))
  exact fun u hu v hv he => AddCircle.injOn_coe_Ico p a hu hv (hinj he)

noncomputable def corner (P : PLKnot) (i : ℤ) (s : ℝ) :=
  vertex P i + min (s-i) 0 • edgeVelocity P (i-1) + max (s-i) 0 • edgeVelocity P i

theorem pl_corner (P : PLKnot) (i : ℤ) {s : ℝ} (hs : s ∈ Icc ((i:ℝ)-1) (i+1)) :
    plCurve P.vertices s = corner P i s := by
  rcases le_total s (i:ℝ) with hl | hr
  · rw [pl_edge P (i-1) s (by push_cast; constructor <;> linarith [hs.1])]
    simp only [corner, min_eq_left (sub_nonpos.mpr hl), max_eq_right (sub_nonpos.mpr hl),
      zero_smul, add_zero, edgeVelocity, sub_add_cancel, Int.cast_sub, Int.cast_one]
    module
  · rw [pl_edge P i s ⟨hr,hs.2⟩]
    simp [corner, min_eq_right (sub_nonneg.mpr hr), max_eq_left (sub_nonneg.mpr hr)]

/-- At a simple polygon vertex both directed edge velocities admit one positive projection. -/
theorem positive_corner (P : PLKnot) (hi : P.IsSimple) (i : ℤ) :
    ∃ (L : R3 →L[ℝ] ℝ) (m : ℝ), 0 < m ∧ m < L (edgeVelocity P (i-1)) ∧ m < L (edgeVelocity P i) := by
  let v := edgeVelocity P (i-1)
  let w := edgeVelocity P i
  have hn : (2 : ℝ) < P.vertices.length := by exact_mod_cast (P.three_le)
  have hi' := injOn_shift (by linarith : (0:ℝ) < P.vertices.length) (pl_periodic P) (fun _ hu _ hz => hi _ _ hu hz) ((i:ℝ)-1)
  have hzero : (0 : R3) ∉ segment ℝ v w := by
    rintro ⟨a,b,ha,hb,hab,he⟩
    let u : ℝ := i-a
    let z : ℝ := i+b
    have hu : u ∈ Ico ((i:ℝ)-1) (i-1+P.vertices.length) := by dsimp [u]; constructor <;> linarith
    have hz : z ∈ Ico ((i:ℝ)-1) (i-1+P.vertices.length) := by dsimp [z]; constructor <;> linarith
    have hc : plCurve P.vertices u = plCurve P.vertices z := by
      rw [pl_corner P i (by dsimp [u]; constructor <;> linarith),
        pl_corner P i (s := z) (by dsimp [z]; constructor <;> linarith)]
      simp [u,z,corner, min_eq_left (neg_nonpos.mpr ha), max_eq_right (neg_nonpos.mpr ha),
        min_eq_right hb, max_eq_left hb]
      exact neg_eq_of_add_eq_zero_right he
    have heq := hi' hu hz hc
    dsimp [u,z] at heq
    linarith
  have hcompact : IsCompact (segment ℝ v w) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨L,m,hm,hL⟩ := geometric_hahn_banach_point_closed
    (convex_segment v w) hcompact.isClosed hzero
  exact ⟨L, m, by simpa using hm, hL _ (left_mem_segment ..), hL _ (right_mem_segment ..)⟩


theorem corner_slope (P : PLKnot) (i : ℤ) {L : R3 →L[ℝ] ℝ} {m : ℝ}
    (hl : m ≤ L (edgeVelocity P (i-1))) (hr : m ≤ L (edgeVelocity P i)) {u v : ℝ} (huv : u ≤ v) :
    m * (v-u) ≤ L (corner P i v - corner P i u) := by
  let a (s : ℝ) := min (s-i) 0
  let b (s : ℝ) := max (s-i) 0
  have h (s : ℝ) : a s + b s = s-i := by simp [a,b,min_add_max]
  have ha : 0 ≤ a v - a u := sub_nonneg.mpr (min_le_min_right 0 (sub_le_sub_right huv _))
  have hb : 0 ≤ b v - b u := sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_right huv _))
  have he : v - u = (a v - a u) + (b v - b u) := by linarith [h v,h u]
  calc
    _ = (a v-a u)*m + (b v-b u)*m := by rw [he]; ring
    _ ≤ (a v-a u)*L (edgeVelocity P (i-1)) + (b v-b u)*L (edgeVelocity P i) :=
      add_le_add (mul_le_mul_of_nonneg_left hl ha) (mul_le_mul_of_nonneg_left hr hb)
    _ = _ := by simp only [corner,map_sub,map_add,map_smul,smul_eq_mul,a,b]; ring

theorem exists_corner (x : ℝ) : ∃ i : ℤ, x ∈ Ioo ((i:ℝ)-1) (i+1) := by
  refine ⟨⌊x + 1/2⌋, ?_⟩
  have h₁ := Int.floor_le (x+1/2)
  have h₂ := Int.lt_floor_add_one (x+1/2)
  constructor <;> linarith

/-- A continuous motion of the vertices, through simple polygons with a fixed number of edges,
has the local projection bounds required to round its corners simultaneously. -/
theorem projectedMotion_of_fixed_vertices {P Q : PLKnot} (V : unitInterval → PLKnot)
    (hp : V 0 = P) (hq : V 1 = Q)
    (hV : ∀ t, (V t).IsSimple ∧ (V t).vertices.length = P.vertices.length)
    (hc : ∀ i : Fin P.vertices.length, Continuous (fun t => (V t).vertices.getD i.val 0)) :
    ProjectedMotion P Q := by
  let n := P.vertices.length
  let k := (n : ℝ) / (2*Real.pi)
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) P.three_le
  have hperiod : 0 < 2*Real.pi := by positivity
  have hk : 0 < k := div_pos (Nat.cast_pos.mpr hn) hperiod
  have hkp : k * (2*Real.pi) = n := div_mul_cancel₀ _ hperiod.ne'
  have hvertex (j : ℤ) : Continuous (fun t => vertex (V t) j) := by
    let a := (j % (n:ℤ)).toNat
    have hpos : (0:ℤ) < n := by exact_mod_cast hn
    have ha : a < n := by
      have := Int.emod_lt_of_pos j hpos
      dsimp [a]
      omega
    simpa only [vertex,(hV _).2,n,a] using hc ⟨a,ha⟩
  have hedge (j : ℤ) : Continuous (fun t => edgeVelocity (V t) j) :=
    (hvertex (j+1)).sub (hvertex j)
  let H (t : unitInterval) (s : ℝ) := plCurve (V t).vertices (k*s)
  have hpar (t : unitInterval) : H t = parameter (V t) := by
    funext s
    simp only [H, parameter,(hV _).2,k,n]
    apply congrArg (plCurve (V t).vertices)
    ring
  refine ⟨H, by rw [hpar,hp], Or.inl (by rw [hpar,hq]), ?_, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    rintro ⟨t,s⟩
    obtain ⟨i,hi⟩ := exists_corner (k*s)
    have hj (j : ℤ) : Continuous (fun z : unitInterval × ℝ => edgeVelocity (V z.1) j) :=
      (hedge j).comp continuous_fst
    have hv : Continuous (fun z : unitInterval × ℝ => vertex (V z.1) i) :=
      (hvertex i).comp continuous_fst
    have hcorner : Continuous (fun z : unitInterval × ℝ => corner (V z.1) i (k*z.2)) := by
      unfold corner
      fun_prop
    have hdom : ∀ᶠ z : unitInterval × ℝ in 𝓝 (t,s), k*z.2 ∈ Ioo ((i:ℝ)-1) (i+1) :=
      (continuous_const.mul continuous_snd).continuousAt (Ioo_mem_nhds hi.1 hi.2)
    apply hcorner.continuousAt.congr_of_eventuallyEq
    filter_upwards [hdom] with z hz
    exact pl_corner (V z.1) i ⟨hz.1.le,hz.2.le⟩
  · intro t
    constructor
    · intro s
      dsimp [H]
      rw [mul_add, hkp, show n = (V t).vertices.length from (hV t).2.symm]
      exact pl_periodic (V t) _
    · intro u hu v hv he
      have hmem {s : ℝ} (hs : s ∈ Ico 0 (2*Real.pi)) : k*s ∈ Ico 0 ((V t).vertices.length:ℝ) := by
        rw [(hV t).2]
        exact ⟨mul_nonneg hk.le hs.1, (mul_lt_mul_of_pos_left hs.2 hk).trans_eq hkp⟩
      exact mul_left_cancel₀ hk.ne' ((hV t).1 _ _ (hmem hu) (hmem hv) he)
  · intro t s
    obtain ⟨i,hi⟩ := exists_corner (k*s)
    obtain ⟨L,m,hm,hl,hr⟩ := positive_corner (V t) (hV t).1 i
    have hnear (j : ℤ) (hj : m < L (edgeVelocity (V t) j)) :
        ∀ᶠ z in 𝓝 t, m < L (edgeVelocity (V z) j) :=
      ((L.continuous.comp (hedge j)).continuousAt).eventually_const_lt hj
    have hdom : ∀ᶠ u : ℝ in 𝓝 s, k*u ∈ Ioo ((i:ℝ)-1) (i+1) :=
      (continuous_const.mul continuous_id).continuousAt (Ioo_mem_nhds hi.1 hi.2)
    obtain ⟨r,hr',hball⟩ := Metric.mem_nhds_iff.mp hdom
    refine ⟨L,r,m*k,hr',mul_pos hm hk,?_⟩
    filter_upwards [hnear _ hl,hnear _ hr] with z hz₁ hz₂
    intro u hu v hv huv
    have hcell {w : ℝ} (hw : w ∈ ball s r) : k*w ∈ Icc ((i:ℝ)-1) (i+1) :=
      ⟨(hball hw).1.le,(hball hw).2.le⟩
    dsimp [H]
    rw [pl_corner (V z) i (hcell hv),pl_corner (V z) i (hcell hu)]
    calc
      _ = m*(k*v-k*u) := by ring
      _ ≤ _ := corner_slope (V z) i hz₁.le hz₂.le (mul_le_mul_of_nonneg_left huv hk.le)

end Submission.Lib.PolygonMotion
