import OMAStatements.S_oeis_a371113

/-!
# Counterexample to Hasler's Conjecture 3 about A371113

Credit: Robert Leshner (@rleshner). The checkpoints list the newly marked
values at or below 48511 in each block. Every such list and the next first
entry are checked by kernel reduction of the original transition across the
entire block. The induction composing these checked blocks starts at (0,0).
-/
namespace OMA.S_oeis_a371113

private theorem run_add (limit n m : ℕ) (s : ℕ × ℕ) :
    run limit (n+m) s = run limit m (run limit n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (advance limit s)

private def bits0 : ℕ := 0
private theorem state0 : run 48511 0 (0,0) = (0,bits0) := rfl

private def bits512 : ℕ := bits0
    ||| (1 <<< 10) ||| (1 <<< 32) ||| (1 <<< 54) ||| (1 <<< 76)
    ||| (1 <<< 98) ||| (1 <<< 111) ||| (1 <<< 131) ||| (1 <<< 151)
    ||| (1 <<< 171) ||| (1 <<< 291) ||| (1 <<< 212) ||| (1 <<< 232)
    ||| (1 <<< 252) ||| (1 <<< 272) ||| (1 <<< 392) ||| (1 <<< 313)
    ||| (1 <<< 343) ||| (1 <<< 363) ||| (1 <<< 383) ||| (1 <<< 404)
    ||| (1 <<< 424) ||| (1 <<< 444) ||| (1 <<< 464) ||| (1 <<< 484)
    ||| (1 <<< 505) ||| (1 <<< 525) ||| (1 <<< 555) ||| (1 <<< 575)
    ||| (1 <<< 695) ||| (1 <<< 616) ||| (1 <<< 636) ||| (1 <<< 656)
    ||| (1 <<< 676) ||| (1 <<< 796) ||| (1 <<< 717) ||| (1 <<< 737)
    ||| (1 <<< 757) ||| (1 <<< 787) ||| (1 <<< 808) ||| (1 <<< 828)
    ||| (1 <<< 848) ||| (1 <<< 868) ||| (1 <<< 888) ||| (1 <<< 909)
    ||| (1 <<< 929) ||| (1 <<< 949) ||| (1 <<< 969) ||| (1 <<< 199)
    ||| (1 <<< 11901) ||| (1 <<< 11211) ||| (1 <<< 11411) ||| (1 <<< 11611)
    ||| (1 <<< 11811) ||| (1 <<< 21021) ||| (1 <<< 21221) ||| (1 <<< 21421)
    ||| (1 <<< 21621) ||| (1 <<< 21821) ||| (1 <<< 31031) ||| (1 <<< 31331)
    ||| (1 <<< 31531) ||| (1 <<< 31731) ||| (1 <<< 41931) ||| (1 <<< 41141)
    ||| (1 <<< 1341) ||| (1 <<< 41541) ||| (1 <<< 41741) ||| (1 <<< 1451)
    ||| (1 <<< 1781) ||| (1 <<< 2012) ||| (1 <<< 12312) ||| (1 <<< 12512)
    ||| (1 <<< 12712) ||| (1 <<< 22912) ||| (1 <<< 2122) ||| (1 <<< 22322)
    ||| (1 <<< 22522) ||| (1 <<< 22722) ||| (1 <<< 32922) ||| (1 <<< 2132)
    ||| (1 <<< 32432) ||| (1 <<< 32632) ||| (1 <<< 32832) ||| (1 <<< 42042)
    ||| (1 <<< 42242) ||| (1 <<< 42442) ||| (1 <<< 42642) ||| (1 <<< 42842)
    ||| (1 <<< 2562) ||| (1 <<< 2672) ||| (1 <<< 3992) ||| (1 <<< 13903)
    ||| (1 <<< 13113) ||| (1 <<< 13413) ||| (1 <<< 13613) ||| (1 <<< 13813)
    ||| (1 <<< 23023) ||| (1 <<< 23223) ||| (1 <<< 23423) ||| (1 <<< 23623)
    ||| (1 <<< 23823) ||| (1 <<< 33033) ||| (1 <<< 3233) ||| (1 <<< 33433)
    ||| (1 <<< 33633) ||| (1 <<< 33833) ||| (1 <<< 43043) ||| (1 <<< 3243)
    ||| (1 <<< 43543) ||| (1 <<< 43743) ||| (1 <<< 3673) ||| (1 <<< 3783)
    ||| (1 <<< 3893) ||| (1 <<< 14904) ||| (1 <<< 14114) ||| (1 <<< 14314)
    ||| (1 <<< 14514) ||| (1 <<< 14714) ||| (1 <<< 24914) ||| (1 <<< 4124)
    ||| (1 <<< 24324) ||| (1 <<< 24624) ||| (1 <<< 24824) ||| (1 <<< 34034)
    ||| (1 <<< 4234) ||| (1 <<< 34434) ||| (1 <<< 34634) ||| (1 <<< 34834)
    ||| (1 <<< 44044) ||| (1 <<< 44244) ||| (1 <<< 44544) ||| (1 <<< 44744)
    ||| (1 <<< 4674) ||| (1 <<< 4784) ||| (1 <<< 5994) ||| (1 <<< 5015)
    ||| (1 <<< 15215) ||| (1 <<< 15415) ||| (1 <<< 15615) ||| (1 <<< 15815)
    ||| (1 <<< 25025) ||| (1 <<< 25225) ||| (1 <<< 25425) ||| (1 <<< 25725)
    ||| (1 <<< 35925) ||| (1 <<< 35135) ||| (1 <<< 35335) ||| (1 <<< 35535)
    ||| (1 <<< 35735)
    ||| (1 <<< 45935) ||| (1 <<< 45145) ||| (1 <<< 5345) ||| (1 <<< 45545)
    ||| (1 <<< 45745) ||| (1 <<< 5785) ||| (1 <<< 6995) ||| (1 <<< 16906)
    ||| (1 <<< 16116) ||| (1 <<< 16316) ||| (1 <<< 16516) ||| (1 <<< 16816)
    ||| (1 <<< 26026) ||| (1 <<< 26226) ||| (1 <<< 26426) ||| (1 <<< 26626)
    ||| (1 <<< 26826) ||| (1 <<< 36036) ||| (1 <<< 6236) ||| (1 <<< 36436)
    ||| (1 <<< 36736) ||| (1 <<< 46936) ||| (1 <<< 46146) ||| (1 <<< 6346)
    ||| (1 <<< 46546) ||| (1 <<< 46746) ||| (1 <<< 6786) ||| (1 <<< 6896)
    ||| (1 <<< 7017) ||| (1 <<< 17217) ||| (1 <<< 17417) ||| (1 <<< 17617)
    ||| (1 <<< 27917) ||| (1 <<< 7127) ||| (1 <<< 27327) ||| (1 <<< 27527)
    ||| (1 <<< 27727) ||| (1 <<< 37927) ||| (1 <<< 37137) ||| (1 <<< 37337)
    ||| (1 <<< 37537) ||| (1 <<< 37837) ||| (1 <<< 47047) ||| (1 <<< 47247)
    ||| (1 <<< 47447) ||| (1 <<< 47647) ||| (1 <<< 47847) ||| (1 <<< 7457)
    ||| (1 <<< 7567) ||| (1 <<< 8997) ||| (1 <<< 8018) ||| (1 <<< 18218)
    ||| (1 <<< 18418) ||| (1 <<< 18618) ||| (1 <<< 18818) ||| (1 <<< 28028)
    ||| (1 <<< 28228) ||| (1 <<< 28428) ||| (1 <<< 28628) ||| (1 <<< 38928)
    ||| (1 <<< 38138) ||| (1 <<< 38338) ||| (1 <<< 38538) ||| (1 <<< 38738)
    ||| (1 <<< 48148) ||| (1 <<< 8348) ||| (1 <<< 8458) ||| (1 <<< 8898)
    ||| (1 <<< 19809) ||| (1 <<< 19119) ||| (1 <<< 19319) ||| (1 <<< 19519)
    ||| (1 <<< 19719) ||| (1 <<< 29919) ||| (1 <<< 9129) ||| (1 <<< 29329)
    ||| (1 <<< 29529) ||| (1 <<< 29729) ||| (1 <<< 39039) ||| (1 <<< 9239)
    ||| (1 <<< 39439) ||| (1 <<< 39639) ||| (1 <<< 39839) ||| (1 <<< 9569)
    ||| (1 <<< 9679) ||| (1 <<< 9899)

set_option maxRecDepth 1000000 in
private theorem check512 : run 48511 512 (0,bits0) = (1072,bits512) := by
  decide +kernel

private theorem state512 : run 48511 512 (0,0) = (1072,bits512) :=
  (run_add 48511 0 512 (0,0)).trans
    ((congrArg (run 48511 512) state0).trans check512)

private def bits1024 : ℕ := bits512
    ||| (1 <<< 10011) ||| (1 <<< 10111) ||| (1 <<< 10211) ||| (1 <<< 10311)
    ||| (1 <<< 10411) ||| (1 <<< 10511) ||| (1 <<< 10611) ||| (1 <<< 10711)
    ||| (1 <<< 10811) ||| (1 <<< 10911) ||| (1 <<< 12031) ||| (1 <<< 12131)
    ||| (1 <<< 12231) ||| (1 <<< 12331) ||| (1 <<< 13041) ||| (1 <<< 13141)
    ||| (1 <<< 13241) ||| (1 <<< 13341) ||| (1 <<< 13441) ||| (1 <<< 14051)
    ||| (1 <<< 14151) ||| (1 <<< 14251) ||| (1 <<< 14351) ||| (1 <<< 14451)
    ||| (1 <<< 14551) ||| (1 <<< 14651) ||| (1 <<< 14751) ||| (1 <<< 14851)
    ||| (1 <<< 14951) ||| (1 <<< 16071) ||| (1 <<< 16171) ||| (1 <<< 16271)
    ||| (1 <<< 16371) ||| (1 <<< 16471) ||| (1 <<< 16571) ||| (1 <<< 16671)
    ||| (1 <<< 16771) ||| (1 <<< 17081) ||| (1 <<< 17181) ||| (1 <<< 17281)
    ||| (1 <<< 17381) ||| (1 <<< 17481) ||| (1 <<< 17581) ||| (1 <<< 17681)
    ||| (1 <<< 17781) ||| (1 <<< 17881) ||| (1 <<< 17981) ||| (1 <<< 29991)
    ||| (1 <<< 29002)

set_option maxRecDepth 1000000 in
private theorem check1024 : run 48511 512 (1072,bits512) = (2100,bits1024) := by
  decide +kernel

private theorem state1024 : run 48511 1024 (0,0) = (2100,bits1024) :=
  (run_add 48511 512 512 (0,0)).trans
    ((congrArg (run 48511 512) state512).trans check1024)

private def bits1536 : ℕ := bits1024
    ||| (1 <<< 20012) ||| (1 <<< 20112) ||| (1 <<< 20212) ||| (1 <<< 20412)
    ||| (1 <<< 20512) ||| (1 <<< 20612) ||| (1 <<< 20712) ||| (1 <<< 20812)
    ||| (1 <<< 20912) ||| (1 <<< 22032) ||| (1 <<< 22132) ||| (1 <<< 22232)
    ||| (1 <<< 22332) ||| (1 <<< 22432) ||| (1 <<< 22532) ||| (1 <<< 22632)
    ||| (1 <<< 22732) ||| (1 <<< 22832) ||| (1 <<< 22932) ||| (1 <<< 24052)
    ||| (1 <<< 24152) ||| (1 <<< 24252) ||| (1 <<< 24352) ||| (1 <<< 24452)
    ||| (1 <<< 24552) ||| (1 <<< 25062)
    ||| (1 <<< 25162) ||| (1 <<< 25262) ||| (1 <<< 25362) ||| (1 <<< 25462)
    ||| (1 <<< 25562) ||| (1 <<< 25662) ||| (1 <<< 26072) ||| (1 <<< 26172)
    ||| (1 <<< 26272) ||| (1 <<< 26372) ||| (1 <<< 26472) ||| (1 <<< 26572)
    ||| (1 <<< 26672) ||| (1 <<< 26772) ||| (1 <<< 26872) ||| (1 <<< 26972)
    ||| (1 <<< 28092) ||| (1 <<< 28192) ||| (1 <<< 28292) ||| (1 <<< 28392)
    ||| (1 <<< 28492) ||| (1 <<< 28592) ||| (1 <<< 28692) ||| (1 <<< 28792)
    ||| (1 <<< 28892) ||| (1 <<< 28992) ||| (1 <<< 30013) ||| (1 <<< 30113)
    ||| (1 <<< 30213)

set_option maxRecDepth 1000000 in
private theorem check1536 : run 48511 512 (2100,bits1024) = (3128,bits1536) := by
  decide +kernel

private theorem state1536 : run 48511 1536 (0,0) = (3128,bits1536) :=
  (run_add 48511 1024 512 (0,0)).trans
    ((congrArg (run 48511 512) state1024).trans check1536)

private def bits2048 : ℕ := bits1536
    ||| (1 <<< 30313) ||| (1 <<< 30413) ||| (1 <<< 30513) ||| (1 <<< 30613)
    ||| (1 <<< 30713) ||| (1 <<< 30813) ||| (1 <<< 30913) ||| (1 <<< 31423)
    ||| (1 <<< 32033) ||| (1 <<< 32133) ||| (1 <<< 32233) ||| (1 <<< 32333)
    ||| (1 <<< 32433) ||| (1 <<< 32533) ||| (1 <<< 32633) ||| (1 <<< 32733)
    ||| (1 <<< 32833) ||| (1 <<< 32933) ||| (1 <<< 34053) ||| (1 <<< 34153)
    ||| (1 <<< 34253) ||| (1 <<< 34353) ||| (1 <<< 34453) ||| (1 <<< 34553)
    ||| (1 <<< 34653) ||| (1 <<< 34753) ||| (1 <<< 34853) ||| (1 <<< 34953)
    ||| (1 <<< 35763) ||| (1 <<< 35863) ||| (1 <<< 35963) ||| (1 <<< 36873)
    ||| (1 <<< 36973) ||| (1 <<< 37983) ||| (1 <<< 38993) ||| (1 <<< 40014)
    ||| (1 <<< 40114) ||| (1 <<< 40214)

set_option maxRecDepth 1000000 in
private theorem check2048 : run 48511 512 (3128,bits1536) = (4159,bits2048) := by
  decide +kernel

private theorem state2048 : run 48511 2048 (0,0) = (4159,bits2048) :=
  (run_add 48511 1536 512 (0,0)).trans
    ((congrArg (run 48511 512) state1536).trans check2048)

private def bits2560 : ℕ := bits2048
    ||| (1 <<< 41024) ||| (1 <<< 41124) ||| (1 <<< 41224) ||| (1 <<< 41324)
    ||| (1 <<< 42034) ||| (1 <<< 42134) ||| (1 <<< 42234) ||| (1 <<< 42334)
    ||| (1 <<< 42434) ||| (1 <<< 42534) ||| (1 <<< 42634) ||| (1 <<< 42734)
    ||| (1 <<< 42834) ||| (1 <<< 42934) ||| (1 <<< 44054) ||| (1 <<< 44154)
    ||| (1 <<< 44254) ||| (1 <<< 44354) ||| (1 <<< 44454) ||| (1 <<< 44554)
    ||| (1 <<< 44654) ||| (1 <<< 44754) ||| (1 <<< 44854) ||| (1 <<< 44954)
    ||| (1 <<< 45764) ||| (1 <<< 45864) ||| (1 <<< 45964) ||| (1 <<< 46874)
    ||| (1 <<< 46974) ||| (1 <<< 48094) ||| (1 <<< 48194) ||| (1 <<< 48294)
    ||| (1 <<< 48394) ||| (1 <<< 48494)

set_option maxRecDepth 1000000 in
private theorem check2560 : run 48511 512 (4159,bits2048) = (5187,bits2560) := by
  decide +kernel

private theorem state2560 : run 48511 2560 (0,0) = (5187,bits2560) :=
  (run_add 48511 2048 512 (0,0)).trans
    ((congrArg (run 48511 512) state2048).trans check2560)

private def bits3072 : ℕ := bits2560

set_option maxRecDepth 1000000 in
private theorem check3072 : run 48511 512 (5187,bits2560) = (6214,bits3072) := by
  decide +kernel

private theorem state3072 : run 48511 3072 (0,0) = (6214,bits3072) :=
  (run_add 48511 2560 512 (0,0)).trans
    ((congrArg (run 48511 512) state2560).trans check3072)

private def bits3584 : ℕ := bits3072

set_option maxRecDepth 1000000 in
private theorem check3584 : run 48511 512 (6214,bits3072) = (7245,bits3584) := by
  decide +kernel

private theorem state3584 : run 48511 3584 (0,0) = (7245,bits3584) :=
  (run_add 48511 3072 512 (0,0)).trans
    ((congrArg (run 48511 512) state3072).trans check3584)

private def bits4096 : ℕ := bits3584

set_option maxRecDepth 1000000 in
private theorem check4096 : run 48511 512 (7245,bits3584) = (8272,bits4096) := by
  decide +kernel

private theorem state4096 : run 48511 4096 (0,0) = (8272,bits4096) :=
  (run_add 48511 3584 512 (0,0)).trans
    ((congrArg (run 48511 512) state3584).trans check4096)

private def bits4608 : ℕ := bits4096

set_option maxRecDepth 1000000 in
private theorem check4608 : run 48511 512 (8272,bits4096) = (9302,bits4608) := by
  decide +kernel

private theorem state4608 : run 48511 4608 (0,0) = (9302,bits4608) :=
  (run_add 48511 4096 512 (0,0)).trans
    ((congrArg (run 48511 512) state4096).trans check4608)

private def bits5120 : ℕ := bits4608
    ||| (1 <<< 19999)

set_option maxRecDepth 1000000 in
private theorem check5120 : run 48511 512 (9302,bits4608) = (10333,bits5120) := by
  decide +kernel

private theorem state5120 : run 48511 5120 (0,0) = (10333,bits5120) :=
  (run_add 48511 4608 512 (0,0)).trans
    ((congrArg (run 48511 512) state4608).trans check5120)

private def bits5632 : ℕ := bits5120

set_option maxRecDepth 1000000 in
private theorem check5632 : run 48511 512 (10333,bits5120) = (11364,bits5632) := by
  decide +kernel

private theorem state5632 : run 48511 5632 (0,0) = (11364,bits5632) :=
  (run_add 48511 5120 512 (0,0)).trans
    ((congrArg (run 48511 512) state5120).trans check5632)

private def bits6144 : ℕ := bits5632

set_option maxRecDepth 1000000 in
private theorem check6144 : run 48511 512 (11364,bits5632) = (12397,bits6144) := by
  decide +kernel

private theorem state6144 : run 48511 6144 (0,0) = (12397,bits6144) :=
  (run_add 48511 5632 512 (0,0)).trans
    ((congrArg (run 48511 512) state5632).trans check6144)

private def bits6656 : ℕ := bits6144

set_option maxRecDepth 1000000 in
private theorem check6656 : run 48511 512 (12397,bits6144) = (13429,bits6656) := by
  decide +kernel

private theorem state6656 : run 48511 6656 (0,0) = (13429,bits6656) :=
  (run_add 48511 6144 512 (0,0)).trans
    ((congrArg (run 48511 512) state6144).trans check6656)

private def bits7168 : ℕ := bits6656

set_option maxRecDepth 1000000 in
private theorem check7168 : run 48511 512 (13429,bits6656) = (14464,bits7168) := by
  decide +kernel

private theorem state7168 : run 48511 7168 (0,0) = (14464,bits7168) :=
  (run_add 48511 6656 512 (0,0)).trans
    ((congrArg (run 48511 512) state6656).trans check7168)

private def bits7680 : ℕ := bits7168

set_option maxRecDepth 1000000 in
private theorem check7680 : run 48511 512 (14464,bits7168) = (15498,bits7680) := by
  decide +kernel

private theorem state7680 : run 48511 7680 (0,0) = (15498,bits7680) :=
  (run_add 48511 7168 512 (0,0)).trans
    ((congrArg (run 48511 512) state7168).trans check7680)

private def bits8192 : ℕ := bits7680

set_option maxRecDepth 1000000 in
private theorem check8192 : run 48511 512 (15498,bits7680) = (16532,bits8192) := by
  decide +kernel

private theorem state8192 : run 48511 8192 (0,0) = (16532,bits8192) :=
  (run_add 48511 7680 512 (0,0)).trans
    ((congrArg (run 48511 512) state7680).trans check8192)

private def bits8704 : ℕ := bits8192

set_option maxRecDepth 1000000 in
private theorem check8704 : run 48511 512 (16532,bits8192) = (17568,bits8704) := by
  decide +kernel

private theorem state8704 : run 48511 8704 (0,0) = (17568,bits8704) :=
  (run_add 48511 8192 512 (0,0)).trans
    ((congrArg (run 48511 512) state8192).trans check8704)

private def bits9216 : ℕ := bits8704

set_option maxRecDepth 1000000 in
private theorem check9216 : run 48511 512 (17568,bits8704) = (18600,bits9216) := by
  decide +kernel

private theorem state9216 : run 48511 9216 (0,0) = (18600,bits9216) :=
  (run_add 48511 8704 512 (0,0)).trans
    ((congrArg (run 48511 512) state8704).trans check9216)

private def bits9728 : ℕ := bits9216

set_option maxRecDepth 1000000 in
private theorem check9728 : run 48511 512 (18600,bits9216) = (19629,bits9728) := by
  decide +kernel

private theorem state9728 : run 48511 9728 (0,0) = (19629,bits9728) :=
  (run_add 48511 9216 512 (0,0)).trans
    ((congrArg (run 48511 512) state9216).trans check9728)

private def bits10240 : ℕ := bits9728

set_option maxRecDepth 1000000 in
private theorem check10240 : run 48511 512 (19629,bits9728) = (20662,bits10240) := by
  decide +kernel

private theorem state10240 : run 48511 10240 (0,0) = (20662,bits10240) :=
  (run_add 48511 9728 512 (0,0)).trans
    ((congrArg (run 48511 512) state9728).trans check10240)

private def bits10752 : ℕ := bits10240

set_option maxRecDepth 1000000 in
private theorem check10752 : run 48511 512 (20662,bits10240) = (21693,bits10752) := by
  decide +kernel

private theorem state10752 : run 48511 10752 (0,0) = (21693,bits10752) :=
  (run_add 48511 10240 512 (0,0)).trans
    ((congrArg (run 48511 512) state10240).trans check10752)

private def bits11264 : ℕ := bits10752

set_option maxRecDepth 1000000 in
private theorem check11264 : run 48511 512 (21693,bits10752) = (22728,bits11264) := by
  decide +kernel

private theorem state11264 : run 48511 11264 (0,0) = (22728,bits11264) :=
  (run_add 48511 10752 512 (0,0)).trans
    ((congrArg (run 48511 512) state10752).trans check11264)

private def bits11776 : ℕ := bits11264

set_option maxRecDepth 1000000 in
private theorem check11776 : run 48511 512 (22728,bits11264) = (23760,bits11776) := by
  decide +kernel

private theorem state11776 : run 48511 11776 (0,0) = (23760,bits11776) :=
  (run_add 48511 11264 512 (0,0)).trans
    ((congrArg (run 48511 512) state11264).trans check11776)

private def bits12288 : ℕ := bits11776

set_option maxRecDepth 1000000 in
private theorem check12288 : run 48511 512 (23760,bits11776) = (24793,bits12288) := by
  decide +kernel

private theorem state12288 : run 48511 12288 (0,0) = (24793,bits12288) :=
  (run_add 48511 11776 512 (0,0)).trans
    ((congrArg (run 48511 512) state11776).trans check12288)

private def bits12800 : ℕ := bits12288

set_option maxRecDepth 1000000 in
private theorem check12800 : run 48511 512 (24793,bits12288) = (25830,bits12800) := by
  decide +kernel

private theorem state12800 : run 48511 12800 (0,0) = (25830,bits12800) :=
  (run_add 48511 12288 512 (0,0)).trans
    ((congrArg (run 48511 512) state12288).trans check12800)

private def bits13312 : ℕ := bits12800

set_option maxRecDepth 1000000 in
private theorem check13312 : run 48511 512 (25830,bits12800) = (26867,bits13312) := by
  decide +kernel

private theorem state13312 : run 48511 13312 (0,0) = (26867,bits13312) :=
  (run_add 48511 12800 512 (0,0)).trans
    ((congrArg (run 48511 512) state12800).trans check13312)

private def bits13824 : ℕ := bits13312

set_option maxRecDepth 1000000 in
private theorem check13824 : run 48511 512 (26867,bits13312) = (27896,bits13824) := by
  decide +kernel

private theorem state13824 : run 48511 13824 (0,0) = (27896,bits13824) :=
  (run_add 48511 13312 512 (0,0)).trans
    ((congrArg (run 48511 512) state13312).trans check13824)

private def bits14336 : ℕ := bits13824

set_option maxRecDepth 1000000 in
private theorem check14336 : run 48511 512 (27896,bits13824) = (28934,bits14336) := by
  decide +kernel

private theorem state14336 : run 48511 14336 (0,0) = (28934,bits14336) :=
  (run_add 48511 13824 512 (0,0)).trans
    ((congrArg (run 48511 512) state13824).trans check14336)

private def bits14848 : ℕ := bits14336

set_option maxRecDepth 1000000 in
private theorem check14848 : run 48511 512 (28934,bits14336) = (29964,bits14848) := by
  decide +kernel

private theorem state14848 : run 48511 14848 (0,0) = (29964,bits14848) :=
  (run_add 48511 14336 512 (0,0)).trans
    ((congrArg (run 48511 512) state14336).trans check14848)

private def bits15360 : ℕ := bits14848

set_option maxRecDepth 1000000 in
private theorem check15360 : run 48511 512 (29964,bits14848) = (30999,bits15360) := by
  decide +kernel

private theorem state15360 : run 48511 15360 (0,0) = (30999,bits15360) :=
  (run_add 48511 14848 512 (0,0)).trans
    ((congrArg (run 48511 512) state14848).trans check15360)

private def bits15872 : ℕ := bits15360

set_option maxRecDepth 1000000 in
private theorem check15872 : run 48511 512 (30999,bits15360) = (32028,bits15872) := by
  decide +kernel

private theorem state15872 : run 48511 15872 (0,0) = (32028,bits15872) :=
  (run_add 48511 15360 512 (0,0)).trans
    ((congrArg (run 48511 512) state15360).trans check15872)

private def bits16170 : ℕ := bits15872

set_option maxRecDepth 1000000 in
private theorem check16170 : run 48511 298 (32028,bits15872) = (32631,bits16170) := by
  decide +kernel

private theorem state16170 : run 48511 16170 (0,0) = (32631,bits16170) :=
  (run_add 48511 15872 298 (0,0)).trans
    ((congrArg (run 48511 298) state15872).trans check16170)

private theorem pair_of_state (k a used : ℕ)
    (h : run (3*k+1) k (0,0) = (a,used)) :
    firstPair k = (a, next used (a+1) (3*k+1+1)) := by
  unfold firstPair
  dsimp only
  rw [h]

private theorem witness : firstPair 16170 = (32631,32634) :=
  (pair_of_state 16170 32631 bits16170 state16170).trans (by decide +kernel)

end OMA.S_oeis_a371113

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a371113.main) := by
  intro h
  have hh := h 16170
  rw [OMA.S_oeis_a371113.witness] at hh
  norm_num at hh
