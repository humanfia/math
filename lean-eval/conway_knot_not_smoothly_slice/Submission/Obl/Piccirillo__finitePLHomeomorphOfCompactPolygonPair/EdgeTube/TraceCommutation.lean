-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TraceCommutation.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.IsotopyExtension

open Set Function LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack

variable {V : Type*} [TopologicalSpace V]

/-- A thickened long arc. The transverse embedding outside the indicated
heights may have bounded image, so the regular neighborhood can be arbitrarily thin. -/
structure BlockChart (m : V) (a b : ℝ) where
  map : V × ℝ → V × ℝ
  cont : Continuous map
  inj : Injective map
  transverse : V → V
  mark : transverse m = m
  off : ∀ z, z.2 ∉ Ioo a b → map z = (transverse z.1,z.2)
  inside : ∀ z, z.2 ∈ Ioo a b → (map z).2 ∈ Icc a b

namespace BlockChart

variable {m : V} {a b : ℝ}

/-- Translate both the input and output of the chart. -/
def atHeight (f : BlockChart m a b) (c : ℝ) (z : V × ℝ) : V × ℝ :=
  shift c (f.map (shift (-c) z))

theorem cont_atHeight (f : BlockChart m a b) : Continuous (uncurry f.atHeight) := by
  change Continuous (fun p : ℝ × (V × ℝ) =>
    ((f.map (p.2.1,-p.1+p.2.2)).1,p.1+(f.map (p.2.1,-p.1+p.2.2)).2))
  have hc : Continuous (fun p : ℝ × (V × ℝ) => f.map (p.2.1,-p.1+p.2.2)) := f.cont.comp (by fun_prop)
  exact hc.fst.prodMk (continuous_fst.add hc.snd)

theorem inj_atHeight (f : BlockChart m a b) (c : ℝ) : Injective (f.atHeight c) :=
  (shift c).injective.comp (f.inj.comp (shift (-c)).injective)

theorem atHeight_off (f : BlockChart m a b) (c : ℝ) (z : V × ℝ)
    (out : z.2 ∉ Ioo (a+c) (b+c)) : f.atHeight c z = (f.transverse z.1,z.2) := by
  have h : (shift (-c) z).2 ∉ Ioo a b := fun ⟨lo,hi⟩ =>
    out ⟨by change a < -c+z.2 at lo; linarith,by change -c+z.2 < b at hi; linarith⟩
  rw [atHeight,f.off _ h]
  simp [shift_apply]

theorem atHeight_inside (f : BlockChart m a b) {c : ℝ} (z : V × ℝ)
    (hz : z.2 ∈ Ioo (a+c) (b+c)) : (f.atHeight c z).2 ∈ Icc (a+c) (b+c) := by
  have h : (shift (-c) z).2 ∈ Ioo a b :=
    ⟨by change a < -c+z.2; linarith [hz.1],by change -c+z.2 < b; linarith [hz.2]⟩
  obtain ⟨lo,hi⟩ := f.inside _ h
  change a+c ≤ c+_ ∧ c+_ ≤ b+c
  constructor <;> linarith

theorem height_bounds (f : BlockChart m a b) {l r c : ℝ} (hl : l ≤ a+c) (hr : b+c ≤ r)
    {z : V × ℝ} (hz : z.2 ∈ Icc l r) : (f.atHeight c z).2 ∈ Icc l r := by
  by_cases h : z.2 ∈ Ioo (a+c) (b+c)
  · exact Icc_subset_Icc hl hr (f.atHeight_inside z h)
  · simpa only [f.atHeight_off c z h] using hz

theorem atHeight_zero (f : BlockChart m a b) (z : V × ℝ) : f.atHeight 0 z = f.map z := by
  simp [atHeight,shift_apply]

theorem atHeight_shift (f : BlockChart m a b) (c : ℝ) (z : V × ℝ) :
    f.atHeight c (shift c z) = shift c (f.map z) := by
  rw [atHeight,shift_shift,neg_add_cancel]
  simp [shift_apply]

end BlockChart

/-- Transport a compact mark written in product coordinates for three-space. -/
theorem transport_in_coordinates (e : (V × ℝ) ≃ₜ R3) (H : ℝ → V × ℝ → V × ℝ)
    {C S U : Set (V × ℝ)} (cC : IsCompact C) (oS : IsOpen S) (oU : IsOpen U)
    (cont : Continuous (uncurry H)) (inj : ∀ r ∈ Icc (0:ℝ) 1, Injective (H r))
    (fixed : ∀ r ∈ Icc (0:ℝ) 1, EqOn (H r) (H 0) S)
    (inside : ∀ r ∈ Icc (0:ℝ) 1, MapsTo (H r) (C \ S) U) :
    ∃ w : V × ℝ ≃ₜ V × ℝ, (∀ x ∉ U, w x = x) ∧
      ∀ x ∈ C, w (H 0 x) = H 1 x := by
  let F (r : ℝ) (x : R3) := e (H r (e.symm x))
  obtain ⟨v,⟨K,_,ku,off⟩,act⟩ := transport_marked_isotopy F
    (cC.image e.continuous) isOpen_univ (subset_univ _) (e.isOpenMap S oS) (e.isOpenMap U oU)
    (e.continuous.comp (cont.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))).continuousOn
    (fun r hr => (e.injective.comp ((inj r hr).comp e.symm.injective)).injOn)
    (fun r hr x hx => by
      obtain ⟨z,hz,rfl⟩ := hx.2
      simp only [F,e.symm_apply_apply,fixed r hr hz])
    (fun r hr x hx => by
      obtain ⟨z,hz,rfl⟩ := hx.1
      exact ⟨H r z,inside r hr ⟨hz,fun hs => hx.2 ⟨_,hs,rfl⟩⟩,by simp [F]⟩)
  refine ⟨(e.trans v).trans e.symm,fun x hx => ?_,fun x hx => ?_⟩
  · have notK : e x ∉ K := by
      intro hk
      obtain ⟨y,hy,eq⟩ := ku hk
      exact hx (e.injective eq ▸ hy)
    change e.symm (v (e x)) = x
    rw [off notK,id_eq,e.symm_apply_apply]
  · have eq := act (e x) ⟨x,hx,rfl⟩
    simp only [F,e.symm_apply_apply] at eq
    exact e.symm_apply_eq.mpr eq

/-- Two thickened arcs can exchange their places in the unit slab. During
the exchange their longitudinal ranges may overlap; the maps on transverse
neighborhoods compose to give embeddings at every time. -/
theorem exchange_blocks (e : (V × ℝ) ≃ₜ R3) {m : V} {a b : ℝ}
    (ha : 0 < a) (hb : b < 1/2) (f g : BlockChart m a b) :
    ∃ w : V × ℝ ≃ₜ V × ℝ, (∀ x, x.2 ∉ Ioo (0:ℝ) 1 → w x = x) ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        w (f.atHeight 0 (g.atHeight (1/2) (m,t))) =
          f.atHeight (1/2) (g.atHeight 0 (m,t)) := by
  let H (r : ℝ) (z : V × ℝ) := f.atHeight (r/2) (g.atHeight ((1-r)/2) z)
  have cont : Continuous (uncurry H) := by
    change Continuous (fun p : ℝ × (V × ℝ) => f.atHeight (p.1/2) (g.atHeight ((1-p.1)/2) p.2))
    have inner : Continuous (fun p : ℝ × (V × ℝ) => g.atHeight ((1-p.1)/2) p.2) :=
      g.cont_atHeight.comp (f := fun p : ℝ × (V × ℝ) => ((1-p.1)/2,p.2)) (by fun_prop)
    exact f.cont_atHeight.comp (f := fun p : ℝ × (V × ℝ) => (p.1/2,g.atHeight ((1-p.1)/2) p.2))
      ((continuous_fst.div_const _).prodMk inner)
  let C := ({m} : Set V) ×ˢ Icc (0:ℝ) 1
  let S : Set (V × ℝ) := Prod.snd ⁻¹' (Iio a ∪ Ioi (b+1/2))
  let U : Set (V × ℝ) := Prod.snd ⁻¹' Ioo (0:ℝ) 1
  have fixed (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (z : V × ℝ) (hz : z ∈ S) :
      H r z = (f.transverse (g.transverse z.1),z.2) := by
    have out (c : ℝ) (hc : c ∈ Icc (0:ℝ) (1/2)) : z.2 ∉ Ioo (a+c) (b+c) := by
      rintro ⟨lo,hi⟩
      rcases (show z.2 < a ∨ b+1/2 < z.2 from hz) with h | h <;> linarith [hc.1,hc.2]
    dsimp only [H]
    rw [g.atHeight_off _ _ (out _ ⟨by linarith [hr.2],by linarith [hr.1]⟩)]
    exact f.atHeight_off _ _ (out _ ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  have inside (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (z : V × ℝ) (hz : z ∉ S) : H r z ∈ U := by
    have zo : z.2 ∈ Icc a (b+1/2) :=
      ⟨le_of_not_gt (fun h => hz (Or.inl h)),le_of_not_gt (fun h => hz (Or.inr h))⟩
    have mid := g.height_bounds (c := (1-r)/2) (by linarith [hr.2]) (by linarith [hr.1]) zo
    have last := f.height_bounds (c := r/2) (by linarith [hr.1]) (by linarith [hr.2]) mid
    exact ⟨ha.trans_le last.1,lt_of_le_of_lt last.2 (by linarith)⟩
  obtain ⟨w,off,act⟩ := transport_in_coordinates e H
    (isCompact_singleton.prod isCompact_Icc : IsCompact C)
    ((isOpen_Iio.union isOpen_Ioi).preimage continuous_snd : IsOpen S)
    (isOpen_Ioo.preimage continuous_snd : IsOpen U) cont
    (fun r _ => (f.inj_atHeight _).comp (g.inj_atHeight _))
    (fun r hr x hx => (fixed r hr x hx).trans (fixed 0 ⟨le_rfl,zero_le_one⟩ x hx).symm)
    (fun r hr z hz => inside r hr z hz.2)
  refine ⟨w,off,fun t ht => ?_⟩
  have eq := act (m,t) ⟨rfl,ht⟩
  simpa only [H,zero_div,sub_zero,sub_self] using eq

/-- An ambient presentation of two composable thickened arcs gives an ambient
presentation of its first arc with the outside line held fixed. -/
theorem extract_first_block (e : (V × ℝ) ≃ₜ R3) {m : V} {a b : ℝ}
    (ha : 0 < a) (hb : b < 1/2) (f g : BlockChart m a b)
    (u : V × ℝ ≃ₜ V × ℝ) (off : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → u x = x)
    (join : ∀ t ∈ Icc (0:ℝ) 1, u (m,t) = f.atHeight 0 (g.atHeight (1/2) (m,t))) :
    ∃ W : V × ℝ ≃ₜ V × ℝ, (∀ x, x.2 ≤ 0 → W x = x) ∧
      (∀ t ∈ Icc (0:ℝ) (1/2), W (m,t) = f.map (m,t)) ∧
      ∀ t : ℝ, 1/2 ≤ t → W (m,t) = (m,t) := by
  obtain ⟨w,offW,eqW⟩ := exchange_blocks e ha hb f g
  let v := u.trans w
  have clock (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      v (m,t) = f.atHeight (1/2) (g.atHeight 0 (m,t)) := by
    change w (u (m,t)) = _
    rw [join t ht,eqW t ht]
  have left (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : u (m,t) = f.map (m,t) := by
    rw [join t ⟨ht.1,by linarith [ht.2]⟩,g.atHeight_off _ _ (fun h => by
      change a+1/2 < t ∧ _ at h; linarith [h.1,ht.2]),g.mark,f.atHeight_zero]
  have bound (F : BlockChart m a b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
      (F.map (m,t)).2 ∈ Icc (0:ℝ) (1/2) := by
    rw [← F.atHeight_zero]
    exact F.height_bounds (by linarith) (by linarith) ht
  have front (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : shift (1/2) (v (m,t)) = u (m,1/2+t) := by
    have hz := bound g t ht
    rw [clock t ⟨ht.1,by linarith [ht.2]⟩,g.atHeight_zero,f.atHeight_off _ _ (fun h => by
      linarith [h.1,hz.2])]
    rw [join _ ⟨by linarith [ht.1],by linarith [ht.2]⟩,
      show (m,1/2+t) = shift (1/2) (m,t) from rfl,g.atHeight_shift,
      f.atHeight_off _ _ (fun h => by change _ ∧ 1/2+_ < b+0 at h; linarith [h.2,hz.1])]
    rfl
  have back (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : v (m,1/2+t) = shift (1/2) (u (m,t)) := by
    rw [clock _ ⟨by linarith [ht.1],by linarith [ht.2]⟩,g.atHeight_off _ _ (fun h => by
      change _ ∧ 1/2+t < b+0 at h; linarith [h.2,ht.1]),g.mark,left t ht]
    exact f.atHeight_shift (1/2) (m,t)
  obtain ⟨W,wo,wl,wr⟩ := cancel_alternating m u v off (fun x hx => by
    change w (u x) = x
    rw [off _ hx,offW _ hx]) front back (fun t ht => (left t ht).symm ▸ (bound f t ht).2)
  exact ⟨W,wo,fun t ht => (wl t ht).trans (left t ht),wr⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack
