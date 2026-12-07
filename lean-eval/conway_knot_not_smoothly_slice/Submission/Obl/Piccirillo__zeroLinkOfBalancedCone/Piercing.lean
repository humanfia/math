import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Polygon
import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Excision

/-! Interpretation of the rational piercing test as a local meridian with the recorded sign. -/

namespace Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
open Set Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
noncomputable section

private theorem cramer (a b c y : Point) :
    triple y b c • a + triple a y c • b + triple a b y • c = triple a b c • y := by
  ext k
  fin_cases k <;> dsimp [triple] <;> ring

private theorem height_combo (a b c : Point) (u v t : ℚ) :
    triple a b (u • a + v • b + t • c) = t * triple a b c := by
  simp [triple]; ring

/-- The unique point cut out by Cramer's rule and its oriented normal. -/
private structure Hit (o : Point) (e f : Edge) where
  t : ℚ
  interior : t ∈ Ioo 0 1
  k : Coord
  strict : k.strict
  point_eq : mix f.1 f.2 t = k.eval o e.1 e.2
  unique : ∀ s : ℚ, mix f.1 f.2 s ∈ disk o e.1 e.2 → s=t
  sign : let A := area (f.2-f.1) (e.1-o) (e.2-o)
         (0 < A ∧ piercing o e f = 1) ∨ (A < 0 ∧ piercing o e f = -1)

private theorem hit_nonempty {o : Point} {e f : Edge} (h : piercing o e f ≠ 0) :
    Nonempty (Hit o e f) := by
  let a := e.1-o
  let b := e.2-o
  let c := f.1-f.2
  let y := f.1-o
  let D := triple a b c
  let u := triple y b c / D
  let v := triple a y c / D
  let t := triple a b y / D
  let ok := D ≠ 0 ∧ 0<u ∧ 0<v ∧ u+v<1 ∧ 0<t ∧ t<1
  have formula : piercing o e f = if ok then (if D<0 then 1 else -1) else 0 := rfl
  have hok : ok := by by_contra hn; exact h (by simp [formula,hn])
  obtain ⟨hD,hu,hv,hs,ht,ht'⟩ := hok
  have eqn : u • a + v • b + t • c = y := by
    calc
      _ = D⁻¹ • (triple y b c • a + triple a y c • b + triple a b y • c) := by
        simp only [u,v,t,div_eq_inv_mul,smul_add,smul_smul]
      _ = y := by rw [cramer]; exact inv_smul_smul₀ hD _
  refine ⟨⟨t,⟨ht,ht'⟩,⟨1-u-v,u,v⟩,⟨by linarith,hu,hv,by ring⟩,?_,?_,?_⟩⟩
  · dsimp only [mix,Coord.eval,bary]
    dsimp only [a,b,c,y] at eqn
    linear_combination (norm := module) -eqn
  · intro s hmem
    obtain ⟨i,j,k,_,_,_,hsum,he⟩ := disk_weights.mp hmem
    have E : j • a + k • b + s • c = y := by
      dsimp only [a,b,c,y]
      unfold mix bary at he
      rw [show i=1-j-k by linarith only [hsum]] at he
      linear_combination (norm := module) -he
    have hh := congrArg (triple a b) E
    rw [height_combo] at hh
    exact (eq_div_iff hD).mpr hh
  · have hd : area (f.2-f.1) a b = -D := by
      rw [show f.2-f.1= -c by dsimp [c]; abel,area_neg_dir,area_eq]
    change (0 < area (f.2-f.1) a b ∧ _) ∨ (area (f.2-f.1) a b < 0 ∧ _)
    rw [hd,formula]
    rcases lt_or_gt_of_ne hD with hlt|hgt
    · exact Or.inl ⟨neg_pos.mpr hlt,by simp [show ok from ⟨hD,hu,hv,hs,ht,ht'⟩,hlt]⟩
    · exact Or.inr ⟨neg_neg_of_pos hgt,by simp [show ok from ⟨hD,hu,hv,hs,ht,ht'⟩,not_lt_of_gt hgt]⟩

private theorem list_sum_edges {M : Type*} [AddCommMonoid M] (q : Loop) (F : Edge → M) :
    ∑ i : Ix q, F (edge i) = ((edges q).map F).sum := by
  have eqn : List.ofFn (@edge q) = edges q := List.ofFn_getElem
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def] using
    congrArg (fun l : List Edge => (l.map F).sum) eqn

theorem face_piercing_sum {q : Loop} (hq : Simple q) {G : Classes (locus q)}
    (hG : ∀ (i : Ix q) (s : ℚ), s ∈ Ioo 0 1 → LocalClass (locus q) (posn i s) (dir i) G)
    (o : Point) (e : Edge) (h : ∀ f ∈ edges q, piercing o e f ≠ 0 ∨
      Disjoint (disk o e.1 e.2) (segment ℚ f.1 f.2)) :
    face (locus q) o e.1 e.2 = ((edges q).map (piercing o e)).sum • G := by
  classical
  let I := {i : Ix q // piercing o e (edge i) ≠ 0}
  let H (i : I) := Classical.choice (hit_nonempty i.2)
  let d (i : I) := if piercing o e (edge i.val) = 1 then dir i.val else -dir i.val
  let P (i : I) : Mark (locus q) :=
    { point := posn i.val (H i).t
      direction := d i
      value := piercing o e (edge i.val) • G
      germ := by
        have g := hG i.val _ (H i).interior
        rcases (H i).sign with ⟨_,pos⟩|⟨_,neg⟩
        · simpa [d,pos] using g
        · simpa [d,neg] using g.reverse }
  have inj : Function.Injective fun i => (P i).point := by
    intro i j he
    exact Subtype.ext (posn_inj hq ⟨(H i).interior.1.le,(H i).interior.2⟩ ⟨(H j).interior.1.le,(H j).interior.2⟩ he).1
  have marked : Marked P Finset.univ (fun i => (H i).k) o e.1 e.2 := by
    refine ⟨fun i _ => (H i).strict,fun i _ => (H i).point_eq,?_,?_⟩
    · intro i _
      rcases (H i).sign with ⟨hh,pos⟩|⟨hh,neg⟩
      · change 0 < area (d i) _ _
        simpa [d,pos,dir] using hh
      · have hne : piercing o e (edge i.val) ≠ 1 := by rw [neg]; decide
        change 0 < area (d i) _ _
        rw [show d i = -dir i.val by simp [d,hne],area_neg_dir]
        exact neg_pos.mpr hh
    · rintro z hz ⟨f,hf,hzf⟩
      have hhit := (h f hf).resolve_right fun hd => disjoint_left.mp hd hz hzf
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hf
      let i : I := ⟨⟨j,hj⟩,hhit⟩
      change z ∈ segment ℚ (edge i.val).1 (edge i.val).2 at hzf
      rw [edge_params] at hzf
      obtain ⟨s,_,rfl⟩ := hzf
      exact ⟨i,Finset.mem_univ _,congrArg (posn i.val) ((H i).unique s hz).symm⟩
  rw [resolve_marks P inj Finset.univ marked]
  change (∑ i : I, piercing o e (edge i.val) • G) = _
  rw [← Finset.sum_smul,← list_sum_edges]
  congr 1
  have all := Fintype.sum_subtype_add_sum_subtype (fun i : Ix q => piercing o e (edge i) ≠ 0)
    (fun i => piercing o e (edge i))
  have hz (i : {i : Ix q // ¬piercing o e (edge i) ≠ 0}) : piercing o e (edge i.val) = 0 :=
    not_ne_iff.mp i.2
  simpa only [hz,Finset.sum_const_zero,add_zero] using all

end
end Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
