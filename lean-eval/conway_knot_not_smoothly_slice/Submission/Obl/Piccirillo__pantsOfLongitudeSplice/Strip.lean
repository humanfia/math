import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Clearance
import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.SpliceLink

/-! A narrow second polygonal annulus attached along a common arc of the first. -/

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice

open Set Filter Submission.Lib.KirbyBands Submission.Lib.KirbySplice
open scoped Topology Pointwise

abbrev side (e : Edge) := segment ℚ e.1 e.2

def velocity (e : Edge) := e.2 - e.1

def panel (e : Edge) (v : Point) := side e + segment ℚ 0 v

theorem panel_spec {e : Edge} {v x : Point} :
    x ∈ panel e v ↔ ∃ y ∈ side e, ∃ t ∈ Icc (0 : ℚ) 1, y+t • v = x := by
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    obtain ⟨t,ht,rfl⟩ := segment_eq_image (𝕜 := ℚ) 0 v ▸ hz
    exact ⟨y,hy,t,ht,by simp⟩
  · rintro ⟨y,hy,t,ht,rfl⟩
    exact ⟨y,hy,t • v,segment_eq_image (𝕜 := ℚ) 0 v ▸ ⟨t,ht,by simp⟩,rfl⟩

theorem secant_mem {U : Submodule ℚ Point} {e : Edge} (he : velocity e ∈ U)
    {x y : Point} (hx : x ∈ side e) (hy : y ∈ side e) : x-y ∈ U := by
  dsimp only [side] at hx hy
  obtain ⟨s,_,rfl⟩ := segment_eq_image (𝕜 := ℚ) e.1 e.2 ▸ hx
  obtain ⟨t,_,rfl⟩ := segment_eq_image (𝕜 := ℚ) e.1 e.2 ▸ hy
  convert U.smul_mem (s-t) he using 1
  unfold velocity; module

private theorem small_disjoint_side {e f : Edge} (h : Disjoint (side e) (side f)) (w : Point) :
    ∀ᶠ s : ℚ in 𝓝 0, ∀ x ∈ side e, x+s • w ∉ side f := by
  simpa only [convexHull_pair] using
    small_shift_clear (A := {e.1,e.2}) (B := {f.1,f.2}) (by simp) (by simp)
      (by simpa only [convexHull_pair] using h) w

/-- A side contacting a swept parallelogram only on its far rim can move forward. -/
theorem Forward.past_panel {V : Finset Point} {v w : Point} (hw : Forward V v w)
    {e f : Edge} (he : velocity e ∈ V) (hf : velocity f ∈ V)
    (contact : ∀ x ∈ side e, ∀ y ∈ side f, ∀ t ∈ Icc (0 : ℚ) 1, y+t • v = x → t = 1) :
    ∀ᶠ s : ℚ in 𝓝 0, 0 < s → ∀ x ∈ side e, x+s • w ∉ panel f v := by
  by_cases h : Disjoint (side e) (panel f v)
  · let F : Set Point := {f.1,f.2} + {0,v}
    have eq : convexHull ℚ F = panel f v := by simp [F,panel,side,convexHull_add]
    have hF : F.Finite := Set.Finite.add (by simp) (by simp)
    have hh := small_shift_clear (A := {e.1,e.2}) (B := F) (by simp) hF
      (by simpa only [convexHull_pair,eq] using h) w
    filter_upwards [hh] with s hs _
    simpa only [convexHull_pair,eq] using hs
  · obtain ⟨z,hez,hfz⟩ := not_disjoint_iff.mp h
    obtain ⟨y₀,hy₀,t,ht,hz⟩ := panel_spec.mp hfz
    have := contact _ hez _ hy₀ _ ht hz
    subst t
    rw [one_smul] at hz
    apply Eventually.of_forall
    rintro s hs x hx hm
    obtain ⟨y,hy,r,hr,hx'⟩ := panel_spec.mp hm
    apply hw _ he _ hf s hs (1-r) (sub_nonneg.mpr hr.2)
    let U := Submodule.span ℚ ({velocity e,velocity f} : Set Point)
    have eU : velocity e ∈ U := Submodule.subset_span (by simp)
    have fU : velocity f ∈ U := Submodule.subset_span (by simp)
    convert U.sub_mem (secant_mem fU hy hy₀) (secant_mem eU hx hez) using 1
    linear_combination (norm := module) hz - hx'

theorem Forward.past_side {V : Finset Point} {v w : Point} (hw : Forward V v w)
    {e f : Edge} (he : velocity e ∈ V) (hf : velocity f ∈ V) :
    ∀ᶠ s : ℚ in 𝓝 0, 0 < s → ∀ x ∈ side e, x+s • w ∉ side f := by
  by_cases h : Disjoint (side e) (side f)
  · filter_upwards [small_disjoint_side h w] with s hs _
    exact hs
  · obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp h
    apply Eventually.of_forall
    intro s hs x hx hy
    apply hw _ he _ hf s hs 0 le_rfl
    let U := Submodule.span ℚ ({velocity e,velocity f} : Set Point)
    have eU : velocity e ∈ U := Submodule.subset_span (by simp)
    have fU : velocity f ∈ U := Submodule.subset_span (by simp)
    convert U.sub_mem (secant_mem fU hy hz') (secant_mem eU hx hz) using 1
    module

theorem locus_translate (p : Loop) (v : Point) :
    locus (p.map (· + v)) = (· + v) '' locus p := by
  have es : edges (p.map (· + v)) = (edges p).map (Prod.map (· + v) (· + v)) := by
    rw [edges,← List.map_rotate,List.zip_map]
    rfl
  ext z
  change (∃ e ∈ edges (p.map (· + v)), z ∈ side e) ↔ _
  rw [es]
  constructor
  · rintro ⟨e,he,hz⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    change z ∈ segment ℚ (f.1+v) (f.2+v) at hz
    obtain ⟨t,ht,he⟩ := segment_eq_image (𝕜 := ℚ) (f.1+v) (f.2+v) ▸ hz
    refine ⟨(1-t) • f.1 + t • f.2,⟨f,hf,segment_eq_image (𝕜 := ℚ) f.1 f.2 ▸ ⟨t,ht,rfl⟩⟩,?_⟩
    linear_combination (norm := module) he
  · rintro ⟨x,⟨e,he,hx⟩,rfl⟩
    obtain ⟨t,ht,rfl⟩ := segment_eq_image (𝕜 := ℚ) e.1 e.2 ▸ hx
    refine ⟨_,List.mem_map_of_mem he,?_⟩
    change _ ∈ segment ℚ (e.1+v) (e.2+v)
    rw [segment_eq_image]
    refine ⟨t,ht,?_⟩
    dsimp; module

def strip (p : Loop) (v : Point) := sweep v '' (locus p ×ˢ Icc (0 : ℚ) 1)

theorem mem_strip {p : Loop} {v z : Point} : z ∈ strip p v ↔ ∃ e ∈ edges p, z ∈ panel e v := by
  constructor
  · rintro ⟨⟨x,t⟩,⟨⟨e,he,hx⟩,ht⟩,rfl⟩
    exact ⟨e,he,panel_spec.mpr ⟨x,hx,t,ht,rfl⟩⟩
  · rintro ⟨e,he,hz⟩
    obtain ⟨x,hx,t,ht,rfl⟩ := panel_spec.mp hz
    exact ⟨(x,t),⟨⟨e,he,hx⟩,ht⟩,rfl⟩

theorem arc_endpoints (x y : Point) (m : Loop) : x ∈ arc x y m ∧ y ∈ arc x y m := by
  rw [← carrier_pathEdges]
  induction m generalizing x with
  | nil => exact ⟨⟨(x,y),by simp [pathEdges],left_mem_segment ..⟩,
      ⟨(x,y),by simp [pathEdges],right_mem_segment ..⟩⟩
  | cons z m ih =>
    obtain ⟨f,hf,hy⟩ := (ih z).2
    exact ⟨⟨(x,z),List.mem_cons_self,left_mem_segment ..⟩,⟨f,List.mem_cons_of_mem _ hf,hy⟩⟩

theorem strip_contact {p k a b t : Loop} {v x y : Point}
    (inj : InjOn (sweep v) (locus k ×ˢ Icc (0 : ℚ) 1))
    (clear : strip k v ∩ arc x y t ⊆ {x,y})
    (rim : locus (circuit x y a b) = locus (k.map (· + v)))
    (old : locus (circuit x y a t) = locus p) :
    strip k v ∩ locus p = arc x y a ∧
      ∀ z ∈ locus k, ∀ s ∈ Icc (0 : ℚ) 1, z+s • v ∈ locus p → s = 1 := by
  have far : arc x y a ⊆ (· + v) '' locus k := by
    rw [← locus_translate,← rim,locus_circuit]
    exact subset_union_left
  have contact : strip k v ∩ locus p = arc x y a := by
    ext z
    constructor
    · rintro ⟨hz,hp⟩
      rw [← old,locus_circuit] at hp
      rcases hp with h|h
      · exact h
      · rcases Set.mem_insert_iff.mp (clear ⟨hz,h⟩) with rfl|h
        · exact (arc_endpoints _ _ _).1
        · obtain rfl := Set.mem_singleton_iff.mp h
          exact (arc_endpoints _ _ _).2
    · intro h
      obtain ⟨z₀,hz₀,hz⟩ := far h
      refine ⟨⟨(z₀,1),⟨hz₀,by simp⟩,?_⟩,?_⟩
      · simpa [sweep] using hz
      · rw [← old,locus_circuit]
        exact Or.inl h
  refine ⟨contact,?_⟩
  intro z hz s hs hx
  have hc : z+s • v ∈ strip k v ∩ locus p := ⟨⟨(z,s),⟨hz,hs⟩,rfl⟩,hx⟩
  obtain ⟨w,hw,he⟩ := far (contact ▸ hc)
  have eq := inj (x₁ := (z,s)) ⟨hz,hs⟩ (x₂ := (w,1)) ⟨hw,by simp⟩ (by simpa [sweep] using he.symm)
  exact congrArg Prod.snd eq

/-- The second strip is embedded, avoids red, and touches the first strip only
at points of its base loop. Its width can be made arbitrarily small. -/
theorem exists_second_strip {p k r : Loop} {v : Point}
    (hred : Disjoint (locus p) (locus r))
    (contact : ∀ x ∈ locus k, ∀ t ∈ Icc (0 : ℚ) 1, x+t • v ∈ locus p → t = 1) :
    ∃ w : Point, ∀ᶠ ε : ℚ in 𝓝 0, 0 < ε →
      InjOn (sweep (ε • w)) (locus p ×ˢ Icc (0 : ℚ) 1) ∧
      Disjoint (strip p (ε • w)) (locus r) ∧
      ∀ x ∈ locus p, ∀ t ∈ Ioc (0 : ℚ) 1, x+t • (ε • w) ∉ strip k v := by
  classical
  let V := (((edges p) ++ edges k).map velocity).toFinset
  obtain ⟨w,hw⟩ := exists_forward V v
  have hp (e) (he : e ∈ edges p) : velocity e ∈ V := by simp [V,List.mem_map_of_mem he]
  have hk (e) (he : e ∈ edges k) : velocity e ∈ V := by simp [V,List.mem_map_of_mem he]
  have clearK : ∀ᶠ s : ℚ in 𝓝 0, ∀ e ∈ edges p, ∀ f ∈ edges k,
      0 < s → ∀ x ∈ side e, x+s • w ∉ panel f v := by
    apply (edges p).finite_toSet.eventually_all.mpr
    intro e he
    apply (edges k).finite_toSet.eventually_all.mpr
    intro f hf
    exact hw.past_panel (hp _ he) (hk _ hf) (fun x hx y hy t ht hxy =>
      contact y ⟨f,hf,hy⟩ t ht (hxy ▸ ⟨e,he,hx⟩))
  have clearP : ∀ᶠ s : ℚ in 𝓝 0, ∀ e ∈ edges p, ∀ f ∈ edges p,
      0 < s → ∀ x ∈ side e, x+s • w ∉ side f := by
    apply (edges p).finite_toSet.eventually_all.mpr
    intro e he
    apply (edges p).finite_toSet.eventually_all.mpr
    exact fun f hf => hw.past_side (hp e he) (hp f hf)
  have clearR : ∀ᶠ s : ℚ in 𝓝 0, ∀ e ∈ edges p, ∀ f ∈ edges r,
      ∀ x ∈ side e, x+s • w ∉ side f := by
    apply (edges p).finite_toSet.eventually_all.mpr
    intro e he
    apply (edges r).finite_toSet.eventually_all.mpr
    intro f hf
    exact small_disjoint_side (disjoint_left.mpr (fun z hz hz' =>
      disjoint_left.mp hred ⟨e,he,hz⟩ ⟨f,hf,hz'⟩)) w
  obtain ⟨l,u,⟨hl,hu⟩,hbox⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((clearK.and clearP).and clearR)
  refine ⟨w, ?_⟩
  filter_upwards [gt_mem_nhds hu] with ε hε hpos
  have inside {s : ℚ} (hs : s ∈ Icc 0 1) : s*ε ∈ Ioo l u :=
    ⟨hl.trans_le (mul_nonneg hs.1 hpos.le),(mul_le_of_le_one_left hpos.le hs.2).trans_lt hε⟩
  have noSelf (x y : Point) (hx : x ∈ locus p) (hy : y ∈ locus p) (s t : ℚ)
      (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (he : x+s • (ε • w) = y+t • (ε • w)) : s ≤ t := by
    by_contra! h
    have he' : x+((s-t)*ε) • w = y := by linear_combination (norm := module) he
    obtain ⟨e,hem,hex⟩ := hx
    obtain ⟨f,hfm,hfy⟩ := hy
    exact (hbox (inside (s := s-t) ⟨by linarith,by linarith [hs.2,ht.1]⟩)).1.2 _ hem _ hfm
      (mul_pos (sub_pos.mpr h) hpos) x hex (he' ▸ hfy)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,s⟩ ⟨hx,hs⟩ ⟨y,t⟩ ⟨hy,ht⟩ he
    have st := le_antisymm (noSelf x y hx hy s t hs ht he) (noSelf y x hy hx t s ht hs he.symm)
    subst t
    exact Prod.ext (add_right_cancel he) rfl
  · apply disjoint_left.mpr
    rintro z ⟨⟨x,s⟩,⟨⟨e,he,hx⟩,hs⟩,rfl⟩ ⟨f,hf,hz⟩
    apply (hbox (inside hs)).2 _ he _ hf x hx
    simpa only [sweep,smul_smul] using hz
  · rintro x ⟨e,he,hx⟩ s hs hm
    obtain ⟨f,hf,hz⟩ := mem_strip.mp hm
    apply (hbox (inside ⟨hs.1.le,hs.2⟩)).1.1 _ he _ hf (mul_pos hs.1 hpos) x hx
    simpa only [smul_smul] using hz

end Submission.Obl.Piccirillo__pantsOfLongitudeSplice
