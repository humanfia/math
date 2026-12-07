import Submission.Obl.Mazur__level_twentyFive_quintic.Coordinates
import Submission.Obl.Mazur__level_twentyFive_quintic.FiveLocalization
import Submission.Obl.Mazur__level_twentyFive_quintic.TangentMultiples
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
noncomputable section
local instance generatorTenDecidableEq : DecidableEq K := Classical.decEq K
open Coordinates
private def x4 : V := ratCoeffs (-2611) (-3172) (-864) (-1092) 1936
private def y4 : V := ratCoeffs (-5773) (-12148) (-103482) (-50284) 85184
private def s4 : V := ratCoeffs 5 (-24) (-38) 8 44
private def inv4 : V := ratCoeffs (-8) 0 (-16) 0 11
private theorem multiple4 : multipleAt 4 (valK x4) (valK y4) :=
  verifyTangentMultiple (s := s4) (inv := inv4) multiple2 (by decide +kernel)
private def x5 : V := ratCoeffs (-3364735910288457071) 1521619387585914449 3780561921032774160 599958330803845184 6235110383606130601
private def y5 : V := ratCoeffs (-10413692815335156082926696055) (-14142102808595340885473583415) (-5601316028531854812339933360) 5496457354094136206809165070 15569197206840405698754330901
private def s5 : V := ratCoeffs (-52199937765) (-1747090344) (-72236197146) (-112873850808) 109868893244
private def inv5 : V := ratCoeffs 112213495248 1696085986880 266416670976 1544566637120 4047669907921
private theorem multiple5 : multipleAt 5 (valK x5) (valK y5) :=
  verifyChordMultiple (s := s5) (inv := inv5) multiple4 generatorAt (by decide +kernel)
private def x10 : V := ratCoeffs (-1055528306468949636689586797398579495868940615748242691299703251847) (-658951777619593908362462570962163805076131001148328895171948691872) (-400213583068473156720522609609130117119086175574226484770971785728) (-1110727861252338925226805144247352035112807843706585044981691919264) 182585139163180863764978403348820693877695895583849120872346998420
private def y10 : V := ratCoeffs 2063972378714228330593190085806450665855189828204710444714969478346392005401846915993616844582840893 (-431507069594093799743453625258456130835452265374161425368291834148489443405278330066295975146957580) 1735657748726537178742091105210853439756088767130458800839231264003546584649447219114197214835244666 797333655003150234144958630315504845465907387375854705169993933503582535021798411239809356858810636 174454888051738756551330764135287480391068579281606937786228098739123294369390365108113998783856200
private def s10 : V := ratCoeffs 517209130408104309865468444823663 (-452590776215372221881138386089120) 1228990850531782209780476134427806 (-949756301316941219689665228686884) 955471452119792179207119759421610
private def inv10 : V := ratCoeffs 112626017063153202830928 (-448308666066064458862463) 472971556158611825917198 (-416993536076388297672431) 191322323598480062819305
private theorem multiple10 : multipleAt 10 (valK x10) (valK y10) :=
  verifyTangentMultiple (s := s10) (inv := inv10) multiple5 (by decide +kernel)
private def tenthRatio : V := ratCoeffs 10108634494155968352520220638380621077498563980765154667805151591891505380 28881705976081617627082033039492242206370221467160575260035801916091881088 22523778919314672094801713306373618982637273730566759959888144260028782592 8737684553447199525061183230414456678541269712191033126995442449278955136 209958814283237747788118600219376144940447075142050700319436207032911423441
private theorem tenthRatio_spec : (5:K)*valK tenthRatio*valK x10=1 := by
  have h : (5:V)*tenthRatio*x10=1 := by decide +kernel
  simpa only [valK_mul,valK_nat 1,valK_nat 5,Nat.cast_ofNat,Nat.cast_one] using congrArg valK h
private def residueDen : ℕ := 209958814283237747788118600219376144940447075142050700319436207032911423441
private def residueNumer : O := 2021726898831193670504044127676124215499712796153030933561030318378301076-120198947374726325147454753523727238522994200791798305139654563836528477847*t+130480044353805583091831502792900410760795699831343772183639353071752610583*t^2-40244225945958109652611483397792337652381161085971933438488152916726493661*t^3
/-- The reciprocal abscissa of 10G divided by 5 has cubic residue at λ. -/
theorem ten_generator_direction : ∃ v : LocalFive,
    Tangent.Reciprocal ((10:ℤ) • generator) (intoK (5*(1-lambdaLocal^3+5*v))) := by
  obtain ⟨v,hv⟩ := (show (residueDen:LocalFive) ∣ intoLocal residueNumer from
    (local_nat_unit _ (by decide +kernel)).dvd)
  have hv' := congrArg intoK hv
  simp only [intoK_local,map_mul,map_natCast] at hv'
  have hd : (residueDen:K) ≠ 0 := by exact_mod_cast (show residueDen ≠ 0 by decide)
  have H : intoK (1-lambdaLocal^3+5*v) = valK tenthRatio := by
    simp only [map_add,map_sub,map_one,map_pow,map_mul,map_ofNat,lambdaLocal,intoK_local]
    rw [show intoK v=(residueNumer:K)/residueDen from
      (eq_div_iff hd).mpr (by simpa only [mul_comm] using hv'.symm)]
    dsimp only [valK,tenthRatio,ratCoeffs,lam,residueNumer,residueDen]
    push_cast
    simp only [NumberField.RingOfIntegers.coe_eq_algebraMap,map_ofNat]
    norm_num
    ring
  obtain ⟨hp,hp'⟩ := multiple10
  refine ⟨v,?_⟩
  rw [show (10:ℤ) • generator=(10:ℕ) • generator by rfl,hp',map_mul,map_ofNat,H]
  exact tenthRatio_spec
end
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
