import Submission.Obl.Piccirillo__collarMoveAcrossCappedPants.Coordinates

namespace Submission.Obl.Piccirillo__collarMoveAcrossCappedPants

open Set Filter Function Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (block Chart collarPoint)
open Submission.Lib.MarkedHandles (carved redCircle)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped ContDiff

noncomputable section

theorem rad_add (x y : Plane) : radius (x+y) ≤ radius x + radius y := by
  have e (p : Plane) : radius p = ‖(⟨p.1,p.2⟩ : ℂ)‖ := by simp [radius,Complex.norm_def,sq]
  rw [e,e,e,show (⟨(x+y).1,(x+y).2⟩ : ℂ) = ⟨x.1,x.2⟩ + (⟨y.1,y.2⟩ : ℂ) by apply Complex.ext <;> rfl]
  exact norm_add_le (⟨x.1,x.2⟩ : ℂ) (⟨y.1,y.2⟩ : ℂ)

theorem rad_sub_comm (x y : Plane) : radius (x-y) = radius (y-x) := by
  simp only [radius,Prod.fst_sub,Prod.snd_sub]; ring_nf

theorem rad_tri (x y z : Plane) : radius (x-z) ≤ radius (x-y)+radius (y-z) := by
  simpa using rad_add (x-y) (y-z)

theorem floorArg_eq (q : Q) : floorArg q = radius (hand q).1^2 - 1 := by
  rw [radius_sq]
  simp [floorArg,hand,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,div_eq_inv_mul, mul_add]

theorem capArg_eq (q : Q) : capArg q = 16*(1-radius (hand q).2^2) := by
  rw [radius_sq]; dsimp [capArg,hand]; ring

theorem floor_le {p : Q} (hp : p ∈ domain) :
    expNegInvGlue (floorArg (bend p)) ≤ depth p.2 := by
  have e := congrArg Prod.snd (bend_eq hp)
  exact (le_add_of_nonneg_right (expNegInvGlue.nonneg _)).trans_eq e

theorem cap_le {p : Q} (hp : p ∈ domain) :
    expNegInvGlue (capArg (bend p)) ≤ depth p.2 := by
  have e := congrArg Prod.snd (bend_eq hp)
  exact (le_add_of_nonneg_left (expNegInvGlue.nonneg _)).trans_eq e

theorem hand_radius_bound {p : Q} (hp : p ∈ domain) : radius (hand (bend p)).1 ≤ 1+p.2 := by
  by_contra! h
  have d := hp.2.1.1
  have pos : 0 < (1+p.2)^2-1 := by nlinarith
  have lt : (1+p.2)^2-1 < floorArg (bend p) := by rw [floorArg_eq]; nlinarith
  exact (flat_strict (pos.trans lt) lt).not_ge (floor_le hp)

theorem wire_fst {p : Q} (hp : p ∈ domain) : (bend p).1.1 = (1+p.2) • (p.1.1-green) :=
  congrArg (fun z : Q => z.1.1) (bend_eq hp)

theorem wire_y {p : Q} (hp : p ∈ domain) : (bend p).1.2 = p.1.2 :=
  congrArg (fun z : Q => z.1.2) (a₁ := levels (bend p)) (a₂ := wire p) (bend_eq hp)

theorem radius_mul {q : Q} (hk : 0 < q.2) : radius (hand q).1 * q.2 = radius q.1.1 := by
  simp [hand,radius_smul,abs_of_pos (inv_pos.mpr hk),mul_comm _ q.2,hk.ne']

theorem k_ge {p : Q} (hp : p ∈ domain) : radius (p.1.1-green) ≤ (bend p).2 := by
  have d := hp.2.1.1
  have k := (bend_mem hp).1
  have prod := radius_mul (zero_lt_one.trans k)
  rw [wire_fst hp,radius_smul,abs_of_pos (by linarith)] at prod
  nlinarith [mul_le_mul_of_nonneg_right (hand_radius_bound hp) (zero_lt_one.trans k).le,
    mul_pos (show 0 < 1+p.2 by linarith) (show 0 < (1:ℝ) by norm_num)]

theorem outer_flat {p : Q} (hp : p ∈ domain) (hk : 17/16 ≤ (bend p).2) :
    radius (hand (bend p)).1 = 1+p.2 ∧ (baseCoord (bend p)).1.1 = p.1.1 := by
  let q := bend p
  have d := hp.2.1.1
  have k0 := zero_lt_one.trans (bend_mem hp).1
  have a : capArg q ≤ 0 := by
    dsimp [capArg,q]
    nlinarith [sq_nonneg ((bend p).1.2),sq_nonneg ((bend p).2-17/16)]
  have eq : level q = depth p.2 := congrArg Prod.snd (bend_eq hp)
  rw [level,expNegInvGlue.zero_of_nonpos a,add_zero] at eq
  have h0 := flat_inj (show 0 < (1+p.2)^2-1 by nlinarith [sq_nonneg p.2]) eq
  rw [floorArg_eq] at h0
  have h : radius (hand q).1 = 1+p.2 := by nlinarith [radius_nonneg (hand q).1]
  refine ⟨h,?_⟩
  change green + q.2 • direction (hand q).1 = p.1.1
  rw [direction,h,show (hand q).1 = q.2⁻¹ • q.1.1 from rfl, wire_fst hp]
  change 0 < q.2 at k0
  simp [smul_smul,k0.ne',show 1+p.2 ≠ 0 by linarith, mul_comm]

theorem baseCoord_far {p : Q} (hp : p ∈ domain) (hd : 3/2 ≤ radius (p.1.1-green)) :
    baseCoord (bend p) = (p.1,-p.2) := by
  have k := hd.trans (k_ge hp)
  obtain ⟨h,e⟩ := outer_flat hp (by linarith)
  exact Prod.ext (Prod.ext e (by simp [baseCoord, thick_far k,wire_y hp])) (by simp [baseCoord,h])

theorem covered {p : Q} (hp : p ∈ domain) : 1 < radius (hand (bend p)).1 ∨ hand (bend p) ∈ twoHandle := by
  by_cases h : 1 < radius (hand (bend p)).1
  · exact Or.inl h
  right
  have hr := le_of_not_gt h
  have a : floorArg (bend p) ≤ 0 := by
    rw [floorArg_eq]
    nlinarith [radius_nonneg (hand (bend p)).1]
  have e : 0 < level (bend p) := (bend_mem hp).2
  rw [level,expNegInvGlue.zero_of_nonpos a,zero_add] at e
  have b : 0 < capArg (bend p) := lt_of_not_ge (fun hh => e.ne' (expNegInvGlue.zero_of_nonpos hh))
  rw [capArg_eq] at b
  exact ⟨by linarith,by nlinarith [radius_nonneg (hand (bend p)).2]⟩

theorem base_block {p : Q} (hp : p ∈ domain) (h : 0 < radius (hand (bend p)).1) :
    (baseCoord (bend p)).1 ∈ block := by
  let q := bend p
  let x := (baseCoord q).1.1
  have hk := (bend_mem hp).1
  have r : radius (x-green) = q.2 := base_radius (zero_lt_one.trans hk) h
  have xy : radius x ≤ 9/2 ∧ 1/2 ≤ radius (x-blue) := by
    by_cases k : 17/16 ≤ q.2
    · rw [show x = p.1.1 from (outer_flat hp k).2]
      exact ⟨hp.2.2.1.le,hp.2.2.2.le⟩
    have g : radius green = 2 := by norm_num [green,radius]
    have gb : radius (green-blue) = 4 := by norm_num [green,blue,radius]
    have u := rad_add (x-green) green
    rw [sub_add_cancel,r,g] at u
    have v := rad_tri green x blue
    rw [rad_sub_comm green x,r,gb] at v
    constructor <;> linarith
  refine ⟨xy.1, xy.2, ?_, ?_⟩
  · change 1/2 ≤ radius (x-green)
    rw [r]
    change 1 < q.2 at hk
    linarith
  · change |thick q.2 * q.1.2| ≤ 1
    rw [abs_mul,abs_of_pos (thick_bounds _).1,wire_y hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) (thick_bounds _).2).trans (hp.1.le.trans (by norm_num))

def floorMap (P : Chart) (p : Q) : FourSpace := (P.coord p.1,p.2)
def floorBack (P : Chart) (a : FourSpace) : Q := (P.coord.symm a.1,a.2)

theorem floorMap_smooth (P : Chart) {p : Q} (h : p.1 ∈ P.coord.source) :
    ContDiffAt ℝ ∞ (floorMap P) p :=
  ((P.smooth.contDiffAt (P.coord.open_source.mem_nhds h)).comp p contDiffAt_fst).prodMk contDiffAt_snd

theorem floorBack_smooth (P : Chart) {a : FourSpace} (h : a.1 ∈ P.coord.target) :
    ContDiffAt ℝ ∞ (floorBack P) a :=
  ((P.smooth_inv.contDiffAt (P.coord.open_target.mem_nhds h)).comp a contDiffAt_fst).prodMk contDiffAt_snd

theorem floor_carved (P : Chart) {p : Q} (hp : p ∈ domain) (h : 1 < radius (hand (bend p)).1) :
    floorMap P (baseCoord (bend p)) ∈ carved := by
  have d := hp.2.1.2
  have r := hand_radius_bound hp
  have no := Set.disjoint_left.mp P.avoidsRed (mem_image_of_mem _ (base_block hp (zero_lt_one.trans h)))
  refine ⟨show 1-radius (hand (bend p)).1 < 0 by linarith,?_⟩
  rintro (a | b)
  · exact no a.1
  · have eq : 1-radius (hand (bend p)).1 = -2 := b.2
    linarith

theorem hand_seam (P : Chart) {q : Q} (hv : hand q ∈ twoHandle) (hk : 1 < q.2) :
    attach (P.tube 1) (hand q) = floorMap P (baseCoord q) := by
  have vr := hv.2
  have e := radius_sq (hand q).2
  change radius (hand q).2^2 = (16*(q.2-1))^2 + q.1.2^2 at e
  have near : q.2 ≤ 9/8 := by
    nlinarith [radius_nonneg (hand q).2,sq_nonneg q.1.2,sq_nonneg (q.2-9/8)]
  change (P.coord (green + (1 + (16*(q.2-1))/16) • direction (hand q).1,q.1.2/16),_) = _
  dsimp [floorMap,baseCoord]
  rw [thick_near near,show 1+16*(q.2-1)/16 = q.2 by ring]
  congr 3
  ring

end
end Submission.Obl.Piccirillo__collarMoveAcrossCappedPants
