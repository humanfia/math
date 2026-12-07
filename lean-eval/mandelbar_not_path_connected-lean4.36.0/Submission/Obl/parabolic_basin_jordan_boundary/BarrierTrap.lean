import Submission.Port.RealIrreducible
import Submission.Obl.jordan_biholomorph_uniform_continuity.Pieces
import Submission.Obl.jordan_biholomorph_uniform_continuity.Janiszewski

namespace Submission.Obl.parabolic_basin_jordan_boundary

open Set Function Filter Topology Metric
open Submission.Obl.parabolic_boundary_conjugacy_germs
open Submission.Obl.jordan_biholomorph_uniform_continuity

/-- **Local trapping at a boundary point, with a barrier.** Let `e` map a bounded Jordan domain
`U` biholomorphically onto a bounded domain `V`, and let `Γ` be a compact preconnected set
containing `frontier V`, disjoint from `V`, and uniformly locally connected in the sense that the
points of `Γ` near any `g ∈ Γ` lie in a small compact preconnected piece of `Γ`. Then the image
of `U ∩ ball x δ` lies in a closed disc of any prescribed radius `η` smaller than the distance
from a fixed image point to `Γ`.

This is the trapping argument of `jordan_biholomorph_uniform_continuity.exists_image_subset_closedBall`
with the Jordan curve `frontier V` replaced by the barrier `Γ`: the circle pieces given by
length–area are grouped by anchors on `frontier V ⊆ Γ` near a finite net of `Γ`, and
Janiszewski's theorem is applied to the closed sets `Γ ∪ closure (image of a group)`. -/
theorem exists_image_subset_closedBall_of_barrier {U V Γ : Set ℂ}
    (hU : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hJU : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U)
    (hV : IsOpen V) (hVc : IsConnected V) (hVb : Bornology.IsBounded V)
    (hΓc : IsCompact Γ) (hΓpre : IsPreconnected Γ)
    (hfr : frontier V ⊆ Γ) (hVΓd : Disjoint V Γ)
    (hulc : ∀ η > (0:ℝ), ∃ ρ > (0:ℝ), ∀ g ∈ Γ, ∃ Λ ⊆ Γ, IsCompact Λ ∧ IsPreconnected Λ ∧
      Γ ∩ closedBall g ρ ⊆ Λ ∧ Λ ⊆ closedBall g η)
    (e : OpenPartialHomeomorph ℂ ℂ) (hUs : U ⊆ e.source)
    (he : AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source)
    (hUV : (fun w : ℂ => e w) '' U = V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {η : ℝ} (hη : 0 < η)
    (hηw : ∀ y ∈ Γ, η < dist (e z₀) y)
    {x : ℂ} (hx : x ∈ frontier U) :
    ∃ δ > 0, ∃ c, (fun w : ℂ => e w) '' (U ∩ ball x δ) ⊆ closedBall c η := by
  classical
  set f : ℂ → ℂ := fun w => e w with hfdef
  set w₀ := f z₀ with hw₀def
  have hw₀V : w₀ ∈ V := hUV ▸ mem_image_of_mem f hz₀
  have hf : DifferentiableOn ℂ f U := he.differentiableOn.mono hUs
  have hinj : InjOn f U := e.injOn.mono hUs
  have hfb : Bornology.IsBounded (f '' U) := hUV ▸ hVb
  have hVtarget : V ⊆ e.target := by
    rw [← hUV]
    rintro _ ⟨u, hu, rfl⟩
    exact e.map_source (hUs hu)
  have hsymmV : ∀ v ∈ V, e.symm v ∈ U ∧ f (e.symm v) = v := by
    rw [← hUV]
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [e.left_inv (hUs hu)]; exact hu
    · simp only [f, e.left_inv (hUs hu)]
  have hΓcl : IsClosed Γ := hΓc.isClosed
  have hVΓ : ∀ v ∈ V, v ∉ Γ := fun v hv hvΓ => disjoint_left.mp hVΓd hv hvΓ
  have hΓne : Γ.Nonempty := by
    have hfrne : (frontier V).Nonempty := by
      rw [nonempty_frontier_iff]
      refine ⟨hVc.nonempty, fun hVu => ?_⟩
      rw [hVu] at hVb
      exact NormedSpace.unbounded_univ ℂ ℂ hVb
    exact hfrne.mono hfr
  -- Step 1: small connected pieces of `Γ` and a finite net.
  obtain ⟨ρ₁, hρ₁, harc⟩ := hulc η hη
  set ρ := min ρ₁ η with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ hη
  have hρρ₁ : ρ ≤ ρ₁ := min_le_left _ _
  have hρη : ρ ≤ η := min_le_right _ _
  have hρ3 : 0 < ρ / 3 := by positivity
  obtain ⟨N, hNΓ, hNfin, hNcov⟩ := finite_cover_balls_of_compact hΓc hρ3
  -- Step 2: a radius below which circles about `x` leave `U` and separate `z₀` from `x`.
  obtain ⟨γU, hγU, hγUinj, hγUr⟩ := hJU
  have hJU' : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U :=
    ⟨γU, hγU, hγUinj, hγUr⟩
  obtain ⟨q, hqfr, hqx⟩ : ∃ q ∈ frontier U, q ≠ x := by
    have h1 : γU 1 ≠ γU (-1) := by
      intro h
      have := hγUinj h
      have h2 := congrArg (fun z : Circle => (z : ℂ)) this
      norm_num at h2
    by_cases hx1 : γU 1 = x
    · exact ⟨γU (-1), hγUr ▸ mem_range_self _, fun h => h1 (hx1.trans h.symm)⟩
    · exact ⟨γU 1, hγUr ▸ mem_range_self _, hx1⟩
  have hz₀x : z₀ ≠ x := by
    rintro rfl
    have := hx.2
    rw [hU.interior_eq] at this
    exact this hz₀
  set R := min (dist z₀ x) (dist q x) with hRdef
  have hR : 0 < R := lt_min (dist_pos.mpr hz₀x) (dist_pos.mpr hqx)
  -- Step 3: length–area.
  obtain ⟨r, hr, hsmall⟩ := exists_radius_preconnected_small_image hU hf hinj hfb x hR hρ3
  set S := sphere x r with hSdef
  have hnot : ¬ S ⊆ U := by
    have hfrpre : IsPreconnected (frontier U) := by
      rw [← hγUr]; exact isPreconnected_range hγU
    have hcont : ContinuousOn (fun y : ℂ => dist y x) (frontier U) :=
      (continuous_id.dist continuous_const).continuousOn
    have hmem : r ∈ Icc (dist x x) (dist q x) := by
      rw [dist_self]
      exact ⟨hr.1.le, (hr.2.trans_le (min_le_right _ _)).le⟩
    obtain ⟨u, hu, hur⟩ := hfrpre.intermediate_value hx hqfr hcont hmem
    intro hSU
    have huU : u ∈ U := hSU (mem_sphere.mpr hur)
    have := hu.2
    rw [hU.interior_eq] at this
    exact this huU
  -- Step 4: a connected approach region inside the circle.
  obtain ⟨δ, hδ, C, hCsub, hCpre, hδC⟩ := jordan_approach hU hUc hUb hJU' hx hr.1
  -- Step 5: components of the circle inside `U`, their anchors and groups.
  set P : ℂ → Set ℂ := fun z => connectedComponentIn (S ∩ U) z with hPdef
  have hPsub : ∀ z, P z ⊆ S ∩ U := fun z => connectedComponentIn_subset _ _
  have hanchor : ∀ z ∈ S ∩ U, ∃ ℓ ∈ Γ, closure (f '' P z) ⊆ closedBall ℓ (ρ / 3) := by
    intro z hz
    obtain ⟨u, hucl, huU⟩ := exists_mem_closure_component_notMem hU hr.1 hz hnot
    obtain ⟨ℓ, hℓfr, hℓcl⟩ := exists_anchor hU hVb e hUs hUV
      ((hPsub z).trans inter_subset_right) hucl huU
    refine ⟨ℓ, hfr hℓfr, closure_minimal ?_ isClosed_closedBall⟩
    rintro _ ⟨w, hw, rfl⟩
    have hball : f '' P z ⊆ closedBall (f w) (ρ / 3) := by
      rintro _ ⟨w', hw', rfl⟩
      rw [mem_closedBall, dist_comm]
      exact (hsmall (P z) (hPsub z) isPreconnected_connectedComponentIn hnot w hw w' hw').le
    have := closure_minimal hball isClosed_closedBall hℓcl
    rw [mem_closedBall] at this ⊢
    rw [dist_comm]
    exact this
  let anchor : Set ℂ → ℂ := fun A =>
    if h : ∃ ℓ ∈ Γ, closure (f '' A) ⊆ closedBall ℓ (ρ / 3) then h.choose else 0
  have hanchor_spec : ∀ z ∈ S ∩ U, anchor (P z) ∈ Γ ∧
      closure (f '' P z) ⊆ closedBall (anchor (P z)) (ρ / 3) := by
    intro z hz
    have h := hanchor z hz
    simp only [anchor, dite_eq_left h]
    exact h.choose_spec
  let grp : ℂ → ℂ := fun z =>
    if h : ∃ g ∈ N, dist (anchor (P z)) g < ρ / 3 then h.choose else 0
  have hgrp_spec : ∀ z ∈ S ∩ U, grp z ∈ N ∧ dist (anchor (P z)) (grp z) < ρ / 3 := by
    intro z hz
    have h : ∃ g ∈ N, dist (anchor (P z)) g < ρ / 3 := by
      have := hNcov (hanchor_spec z hz).1
      simp only [mem_iUnion, mem_ball] at this
      obtain ⟨g, hg, hd⟩ := this
      exact ⟨g, hg, hd⟩
    simp only [grp, dite_eq_left h]
    exact h.choose_spec
  have hgrp_const : ∀ z, ∀ w ∈ P z, grp w = grp z := by
    intro z w hw
    have hPeq : P z = P w := connectedComponentIn_eq hw
    simp only [grp, hPeq]
  set Y : ℂ → Set ℂ := fun g => {z | z ∈ S ∩ U ∧ grp z = g} with hYdef
  have hYsub : ∀ g, Y g ⊆ S ∩ U := fun g z hz => hz.1
  -- each group is closed in `U`
  have hYclosed : ∀ g, closure (Y g) ∩ U ⊆ Y g := by
    rintro g u ⟨hucl, huU⟩
    have huS : u ∈ S := closure_minimal (fun z hz => (hYsub g hz).1) isClosed_sphere hucl
    obtain ⟨ε, hε, hεsub⟩ := exists_sphere_inter_ball_subset_component hU hr.1 ⟨huS, huU⟩
    obtain ⟨y, hyY, hyd⟩ := Metric.mem_closure_iff.mp hucl ε hε
    have hyP : y ∈ P u := hεsub ⟨(hYsub g hyY).1, by rw [mem_ball, dist_comm]; exact hyd⟩
    refine ⟨⟨huS, huU⟩, ?_⟩
    rw [← hgrp_const u y hyP]
    exact hyY.2
  -- and its image is closed in `V`
  have hfYclosed : ∀ g, closure (f '' Y g) ∩ V ⊆ f '' Y g := by
    rintro g v ⟨hvcl, hvV⟩
    obtain ⟨hu, hfu⟩ := hsymmV v hvV
    have hcont : ContinuousAt e.symm v := e.continuousAt_symm (hVtarget hvV)
    have himg : e.symm '' (f '' Y g) = Y g := by
      rw [image_image]
      conv_rhs => rw [← image_id (Y g)]
      apply image_congr
      intro z hz
      exact e.left_inv (hUs (hYsub g hz).2)
    have h1 : e.symm v ∈ closure (Y g) := by
      have := mem_closure_image hcont hvcl
      rwa [himg] at this
    exact ⟨e.symm v, hYclosed g ⟨h1, hu⟩, hfu⟩
  have hfYV : ∀ g, f '' Y g ⊆ V := fun g => hUV ▸ image_mono (fun z hz => (hYsub g hz).2)
  -- distinct groups have closures meeting only on `Γ`
  have hdisj : ∀ g h, g ≠ h → closure (f '' Y g) ∩ closure (f '' Y h) ⊆ Γ := by
    rintro g h hgh v ⟨hvg, hvh⟩
    by_cases hvV : v ∈ V
    · exfalso
      obtain ⟨a, ha, rfl⟩ := hfYclosed g ⟨hvg, hvV⟩
      obtain ⟨b, hb, hab⟩ := hfYclosed h ⟨hvh, hvV⟩
      have : b = a := hinj (hYsub h hb).2 (hYsub g ha).2 hab
      subst this
      exact hgh (ha.2.symm.trans hb.2)
    · apply hfr
      refine ⟨closure_mono (hfYV g) hvg, ?_⟩
      rw [hV.interior_eq]
      exact hvV
  set Sg : ℂ → Set ℂ := fun g => Γ ∪ closure (f '' Y g) with hSgdef
  have hSgclosed : ∀ g, IsClosed (Sg g) := fun g => hΓcl.union isClosed_closure
  have hΓSg : ∀ g, Γ ⊆ Sg g := fun g => subset_union_left
  have hSginter : ∀ g h, g ≠ h → Sg g ∩ Sg h ⊆ Γ := by
    rintro g h hgh v ⟨hvg | hvg, hvh | hvh⟩
    · exact hvg
    · exact hvg
    · exact hvh
    · exact hdisj g h hgh ⟨hvg, hvh⟩
  -- Step 6: the approach region separated from `w₀`.
  obtain ⟨c₀, hc₀U, hc₀δ⟩ : (U ∩ ball x δ).Nonempty := by
    obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hx.1 δ hδ
    exact ⟨y, hyU, by rw [mem_ball, dist_comm]; exact hyd⟩
  have hc₀C : c₀ ∈ C := hδC ⟨hc₀U, hc₀δ⟩
  set p := f c₀ with hpdef
  have hpV : p ∈ V := hUV ▸ mem_image_of_mem f hc₀U
  set s := hNfin.toFinset with hsdef
  have hNne : N.Nonempty := by
    obtain ⟨y, hy⟩ := hΓne
    have := hNcov hy
    simp only [mem_iUnion] at this
    obtain ⟨g, hg, -⟩ := this
    exact ⟨g, hg⟩
  have hsep : ¬ JoinedIn (⋃ g ∈ s, Sg g)ᶜ p w₀ := by
    rintro ⟨γ, hγ⟩
    obtain ⟨g₀, hg₀⟩ := hNne
    have hγΓ : ∀ t, γ t ∉ Γ := by
      intro t ht
      apply hγ t
      exact mem_iUnion₂.mpr ⟨g₀, hNfin.mem_toFinset.mpr hg₀, hΓSg g₀ ht⟩
    have hγV : ∀ t, γ t ∈ V := by
      have hsub : range γ ⊆ V := by
        apply preconnected_subset_of_avoids_frontier hV (isPreconnected_range γ.continuous)
        · rw [disjoint_left]
          rintro _ ⟨t, rfl⟩ hfrt
          exact hγΓ t (hfr hfrt)
        · exact ⟨p, ⟨0, γ.source⟩, hpV⟩
      exact fun t => hsub (mem_range_self t)
    have hγ'c : Continuous fun t => e.symm (γ t) :=
      e.symm.continuousOn.comp_continuous γ.continuous fun t => hVtarget (hγV t)
    have h0 : e.symm (γ 0) = c₀ := by
      rw [γ.source, hpdef]
      exact e.left_inv (hUs hc₀U)
    have h1 : e.symm (γ 1) = z₀ := by
      rw [γ.target, hw₀def]
      exact e.left_inv (hUs hz₀)
    have hmem : r ∈ Icc (dist (e.symm (γ 0)) x) (dist (e.symm (γ 1)) x) := by
      rw [h0, h1]
      refine ⟨(mem_ball.mp (hCsub hc₀C).2).le, ?_⟩
      exact (hr.2.trans_le (min_le_left _ _)).le
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 (hγ'c.dist continuous_const) hmem
    have htU : e.symm (γ t) ∈ U := (hsymmV (γ t) (hγV t)).1
    have htS : e.symm (γ t) ∈ S ∩ U := ⟨mem_sphere.mpr ht, htU⟩
    apply hγ t
    refine mem_iUnion₂.mpr ⟨grp (e.symm (γ t)), hNfin.mem_toFinset.mpr (hgrp_spec _ htS).1, ?_⟩
    refine Or.inr (subset_closure ⟨e.symm (γ t), ⟨htS, rfl⟩, ?_⟩)
    exact (hsymmV (γ t) (hγV t)).2
  obtain ⟨g, hgs, hgsep⟩ : ∃ g ∈ s, ¬ JoinedIn (Sg g)ᶜ p w₀ := by
    by_contra hcon
    push Not at hcon
    exact hsep (joinedIn_compl_biUnion s hSgclosed hΓpre hΓSg hSginter hV hVb hfr hpV hcon)
  have hgN : g ∈ N := hNfin.mem_toFinset.mp hgs
  have hgΓ : g ∈ Γ := hNΓ hgN
  -- Step 7: trap near `g`.
  obtain ⟨Λ, hΛΓ, hΛc, hΛpre, hΛin, hΛout⟩ := harc g hgΓ
  have hfYball : f '' Y g ⊆ closedBall g (2 * ρ / 3) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzSU, hzg⟩ := hz
    have h1 := (hanchor_spec z hzSU).2 (subset_closure (mem_image_of_mem f
      (mem_connectedComponentIn hzSU)))
    have h2 := (hgrp_spec z hzSU).2
    rw [hzg] at h2
    rw [mem_closedBall] at h1 ⊢
    calc dist (f z) g ≤ dist (f z) (anchor (P z)) + dist (anchor (P z)) g := dist_triangle _ _ _
      _ ≤ ρ / 3 + ρ / 3 := by linarith
      _ = 2 * ρ / 3 := by ring
  have hclball : closure (f '' Y g) ⊆ closedBall g (2 * ρ / 3) :=
    closure_minimal hfYball isClosed_closedBall
  set S' := closure (f '' Y g) ∪ Λ with hS'def
  have hS'ball : S' ⊆ closedBall g η := by
    apply union_subset (hclball.trans (closedBall_subset_closedBall (by linarith))) hΛout
  have hS'Γ : S' ∩ Γ = Λ := by
    apply subset_antisymm
    · rintro v ⟨hv | hv, hvΓ⟩
      · apply hΛin
        refine ⟨hvΓ, ?_⟩
        have := hclball hv
        rw [mem_closedBall] at this ⊢
        linarith
      · exact hv
    · intro v hv
      exact ⟨Or.inr hv, hΛΓ hv⟩
  have hblob : ∀ p' ∈ V, ¬ JoinedIn (Sg g)ᶜ p' w₀ → p' ∈ closedBall g η := by
    intro p' hp'V hp'sep
    by_contra hp'
    have hw₀b : w₀ ∉ closedBall g η := by
      rw [mem_closedBall, not_le]
      exact hηw g hgΓ
    have hj1 : JoinedIn S'ᶜ p' w₀ :=
      (joinedIn_compl_closedBall hp' hw₀b).mono (compl_subset_compl.mpr hS'ball)
    have hj2 : JoinedIn Γᶜ p' w₀ :=
      (((hV.isConnected_iff_isPathConnected).mp hVc).joinedIn p' hp'V w₀ hw₀V).mono
        (fun v hv => hVΓ v hv)
    have hj := joinedIn_compl_union (isClosed_closure.union hΛc.isClosed) hΓcl
      (by rw [hS'Γ]; exact hΛpre) hV hVb (hfr.trans subset_union_right) hp'V hj1 hj2
    apply hp'sep
    apply hj.mono
    apply compl_subset_compl.mpr
    rintro v (hv | hv)
    · exact Or.inr hv
    · exact Or.inl (Or.inl hv)
  -- Step 8: the whole approach region is trapped.
  have hfC : f '' C ⊆ (Sg g)ᶜ := by
    rintro _ ⟨c, hc, rfl⟩ (hv | hv)
    · exact hVΓ _ (hUV ▸ mem_image_of_mem f (hCsub hc).1) hv
    · obtain ⟨y, hy, hyc⟩ := hfYclosed g ⟨hv, hUV ▸ mem_image_of_mem f (hCsub hc).1⟩
      have : y = c := hinj (hYsub g hy).2 (hCsub hc).1 hyc
      subst this
      have hyS : y ∈ S := (hYsub g hy).1
      have hyb : y ∈ ball x r := (hCsub hc).2
      rw [mem_sphere] at hyS
      rw [mem_ball] at hyb
      linarith
  have hfCpre : IsPreconnected (f '' C) :=
    hCpre.image f (hf.continuousOn.mono fun c hc => (hCsub hc).1)
  have hOpen : IsOpen (Sg g)ᶜ := (hSgclosed g).isOpen_compl
  have hpC : p ∈ f '' C := mem_image_of_mem f hc₀C
  have hcomp : f '' C ⊆ connectedComponentIn (Sg g)ᶜ p :=
    hfCpre.subset_connectedComponentIn hpC hfC
  have hcompPC : IsPathConnected (connectedComponentIn (Sg g)ᶜ p) :=
    (hOpen.connectedComponentIn.isConnected_iff_isPathConnected).mp
      (isConnected_connectedComponentIn_iff.mpr (hfC hpC))
  refine ⟨δ, hδ, g, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  have hcC : c ∈ C := hδC hc
  apply hblob (f c) (hUV ▸ mem_image_of_mem f hc.1)
  intro hj
  apply hgsep
  have hpp : JoinedIn (Sg g)ᶜ p (f c) :=
    (hcompPC.joinedIn p (hcomp hpC) (f c) (hcomp (mem_image_of_mem f hcC))).mono
      (connectedComponentIn_subset _ _)
  exact hpp.trans hj

/-- **Carathéodory continuity on the disc with a barrier.** Let `e` be an analytic open partial
homeomorphism mapping the unit disc onto a bounded domain `V`, and let `Γ` be a compact
preconnected set containing `frontier V`, disjoint from `V`, whose points have uniformly small
compact preconnected neighbourhoods in `Γ`. Then `e` is uniformly continuous on the disc. Every
boundary cluster set is a single point by `exists_image_subset_closedBall_of_barrier`, applied to
the Jordan domain `ball 0 1`, and the compactness reduction
`uniformContinuousOn_of_subsingleton_boundaryCluster` finishes. -/
theorem uniformContinuousOn_disc_of_barrier {V Γ : Set ℂ}
    (hV : IsOpen V) (hVc : IsConnected V) (hVb : Bornology.IsBounded V)
    (hΓc : IsCompact Γ) (hΓpre : IsPreconnected Γ)
    (hfr : frontier V ⊆ Γ) (hVΓ : Disjoint V Γ)
    (hulc : ∀ η > (0:ℝ), ∃ ρ > (0:ℝ), ∀ g ∈ Γ, ∃ Λ ⊆ Γ, IsCompact Λ ∧ IsPreconnected Λ ∧
      Γ ∩ Metric.closedBall g ρ ⊆ Λ ∧ Λ ⊆ Metric.closedBall g η)
    (e : OpenPartialHomeomorph ℂ ℂ) (hes : Metric.ball (0:ℂ) 1 ⊆ e.source)
    (he : AnalyticOnNhd ℂ (fun w => e w) e.source)
    (hev : (fun w => e w) '' Metric.ball (0:ℂ) 1 = V) :
    UniformContinuousOn (fun w => e w) (Metric.ball (0:ℂ) 1) := by
  have hU : IsOpen (ball (0:ℂ) 1) := isOpen_ball
  have hUc : IsConnected (ball (0:ℂ) 1) := isConnected_ball one_pos
  have hUb : Bornology.IsBounded (ball (0:ℂ) 1) := isBounded_ball
  have hJU : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      range γ = frontier (ball (0:ℂ) 1) := by
    refine ⟨(↑), continuous_subtype_val, Circle.coe_injective, ?_⟩
    rw [frontier_ball (0:ℂ) one_ne_zero]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      simp
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  apply uniformContinuousOn_of_subsingleton_boundaryCluster hU hUb (e.continuousOn.mono hes)
    (hev.symm ▸ hVb)
  intro x hx y₁ hy₁ y₂ hy₂
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  have hw₀V : e z₀ ∈ V := hev ▸ mem_image_of_mem (fun w : ℂ => e w) hz₀
  obtain ⟨d, hd, hdist⟩ : ∃ d > 0, ∀ y ∈ Γ, d ≤ dist (e z₀) y := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV _ hw₀V
    refine ⟨ε, hε, fun y hy => ?_⟩
    by_contra h
    push Not at h
    exact disjoint_left.mp hVΓ (hball (by rw [mem_ball, dist_comm]; exact h)) hy
  apply eq_of_forall_dist_le
  intro ε hε
  set η := min (ε / 2) (d / 2) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηd : ∀ y ∈ Γ, η < dist (e z₀) y := fun y hy =>
    lt_of_lt_of_le ((min_le_right _ _).trans_lt (by linarith)) (hdist y hy)
  obtain ⟨δ, hδ, c, hsub⟩ := exists_image_subset_closedBall_of_barrier hU hUc hUb hJU hV hVc
    hVb hΓc hΓpre hfr hVΓ hulc e hes he hev hz₀ hη hηd hx
  have hmem : ∀ y ∈ boundaryCluster (ball (0:ℂ) 1) (fun w : ℂ => e w) x, dist y c ≤ η := by
    intro y hy
    have hset : ball (0:ℂ) 1 ∩ ball x δ ∈ 𝓝[ball (0:ℂ) 1] x :=
      inter_mem_nhdsWithin _ (ball_mem_nhds x hδ)
    have hcl : y ∈ closure ((fun w : ℂ => e w) '' (ball (0:ℂ) 1 ∩ ball x δ)) :=
      hy.clusterPt.mem_closure_of_mem _ (Filter.image_mem_map hset)
    exact mem_closedBall.mp (closure_minimal hsub isClosed_closedBall hcl)
  calc dist y₁ y₂ ≤ dist y₁ c + dist c y₂ := dist_triangle _ _ _
    _ ≤ η + η := by
      have h1 := hmem y₁ hy₁
      have h2 := hmem y₂ hy₂
      rw [dist_comm] at h2
      linarith
    _ ≤ ε := by linarith [min_le_left (ε / 2) (d / 2)]

end Submission.Obl.parabolic_basin_jordan_boundary
