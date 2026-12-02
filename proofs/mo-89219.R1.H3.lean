import OMAReductions.R_mo_89219_R1

/-!
# Strict concavity of the binary minimax integrals at every positive depth

Fold the two sides of the fixed point together using the coordinates (z^2)
and (1-z). Their common iterate is U(z)=2z²-z⁴ on [r,1], where r²=1-r.
Integrating by parts expresses the second difference as the integral of an
explicit polynomial score against the derivative of U iterated n+2 times.

The score is nonnegative up to 4/5, at least 1/100 on [17/25,39/50], and
at least −1/10 on [4/5,1]. The integer interpolation coefficients verify
these bounds in the kernel. At depth three the image of the middle interval
is more than ten times as long as the image of the tail. Concavity preserves
that inequality under every subsequent iteration, giving a positive integral.
The all-arity argument uses U(z)=1-(1-z^c)^c. Its derivative decreases
on [r,1] by Bernoulli's inequality, so the same interval comparison
applies in every arity. For c=3 a rational interval checker verifies the
score bounds. A divided-difference factorization controls the fixed point.
Source https://mathoverflow.net/questions/89219
Credit @Oceanswave
-/

namespace MinimaxBinary
open Set MeasureTheory intervalIntegral OMA.S_mo_89219
noncomputable def U (z : ℝ) := 2*z^2-z^4
noncomputable def B (n : ℕ) := U^[n]
noncomputable def speed (z : ℝ) := 4*z*(1-z^2)
noncomputable def J : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun z => speed (B n z)*J n z
noncomputable def r := (Real.sqrt 5-1)/2

theorem r_bounds : 3/5 ≤ r ∧ r ≤ 17/25 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  dsimp [r]
  constructor <;> nlinarith [Real.sqrt_nonneg 5]
theorem r_eq : r^2=1-r := by
  dsimp [r]; nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]
theorem U_r : U r=r := by
  unfold U
  rw [show r^4=(r^2)^2 by ring,r_eq]
  nlinarith only [r_eq]
theorem U_one : U 1=1 := by norm_num [U]
theorem U_step (n : ℕ) (z : ℝ) : B (n+1) z=U (B n z) := Function.iterate_succ_apply' _ _ _
theorem B_add (i n : ℕ) (z : ℝ) : B i (B n z)=B (i+n) z :=
  (Function.iterate_add_apply _ _ _ _).symm
theorem B_r (n : ℕ) : B n r=r := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_r]
theorem B_one (n : ℕ) : B n 1=1 := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_one]
theorem B_cont (n : ℕ) : Continuous (B n) := (show Continuous U by unfold U; fun_prop).iterate _
theorem J_cont (n : ℕ) : Continuous (J n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ((show Continuous speed by unfold speed; fun_prop).comp (B_cont n)).mul ih
theorem B_deriv (n : ℕ) (z : ℝ) : HasDerivAt (B n) (J n z) z := by
  induction n with
  | zero => exact hasDerivAt_id _
  | succ n ih =>
    have h (v : ℝ) : HasDerivAt U (speed v) v := by
      convert (((hasDerivAt_id v).pow 2).const_mul 2).sub ((hasDerivAt_id v).pow 4) using 1 <;> try rfl
      simp [speed]; ring
    rw [show B (n+1) = U ∘ B n from funext (U_step n)]
    exact (h (B n z)).comp z ih

theorem U_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : U a ≤ U b := by
  have aa := mul_self_le_mul_self ha (hab.trans hb)
  have bb := mul_self_le_mul_self (ha.trans hab) hb
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ a+b))
    (show 0 ≤ 2-a^2-b^2 by nlinarith only [aa,bb])
  unfold U; linarith only [h]
theorem B_mem (n : ℕ) {z : ℝ} (hz : z ∈ Icc r 1) : B n z ∈ Icc r 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [U_step]
    exact ⟨U_r ▸ U_le _ _ (by linarith [r_bounds.1]) ih.1 ih.2,
      U_one ▸ U_le _ _ (by linarith [r_bounds.1,ih.1]) ih.2 le_rfl⟩
theorem B_order (n : ℕ) {x y : ℝ} (hx : r ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    B n x ≤ B n y := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rw [U_step,U_step]
    exact U_le _ _ (by linarith [(B_mem n ⟨hx,hxy.trans hy⟩).1,r_bounds.1]) ih (B_mem n ⟨hx.trans hxy,hy⟩).2
theorem J_nonneg (n : ℕ) {z : ℝ} (hz : z ∈ Icc r 1) : 0 ≤ J n z := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    have mem := B_mem n hz
    have hp : 0 ≤ B n z := by linarith [r_bounds.1,mem.1]
    have h := mul_self_le_mul_self hp mem.2
    exact mul_nonneg (mul_nonneg (by positivity) (by nlinarith [h] : 0≤1-(B n z)^2)) ih

theorem U_lt_one {z : ℝ} (ha : r ≤ z) (hb : z < 1) : U z < 1 := by
  have h : 0 < (1-z^2)^2 := by
    apply sq_pos_of_pos
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 1+z by linarith [r_bounds.1])]
  unfold U; linarith only [h]
theorem B_lt_one (n : ℕ) {z : ℝ} (ha : r ≤ z) (hb : z < 1) : B n z < 1 := by
  induction n with
  | zero => exact hb
  | succ n ih => rw [U_step]; exact U_lt_one (B_mem n ⟨ha,hb.le⟩).1 ih

/-- The middle interval remains more than ten times as long as the upper tail
after three applications of U and after every subsequent application. -/
theorem separation (n : ℕ) : 10*(1-B (3+n) (4/5)) < B (3+n) (39/50)-B (3+n) (17/25) := by
  induction n with
  | zero => norm_num [B,Function.iterate_succ_apply',U]
  | succ n ih =>
    let a := B (3+n) (17/25)
    let b := B (3+n) (39/50)
    let t := B (3+n) (4/5)
    have ha : 3/5 ≤ a := r_bounds.1.trans (B_mem _ ⟨r_bounds.2,by norm_num⟩).1
    have ab : a ≤ b := B_order _ r_bounds.2 (by norm_num) (by norm_num)
    have bt : b ≤ t := B_order _ (by linarith [r_bounds.2]) (by norm_num) (by norm_num)
    have ht : t < 1 := B_lt_one _ (by linarith [r_bounds.2]) (by norm_num)
    have ta : 0 < speed t := by
      dsimp [speed]; apply mul_pos (by linarith) ; nlinarith [mul_pos (sub_pos.mpr ht) (show 0<1+t by linarith)]
    have bb : 9/25 ≤ b*b := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/5) (ha.trans ab)]
    have aa : 9/25 ≤ a*a := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/5) ha]
    have cross : a*a ≤ a*b := mul_le_mul_of_nonneg_left ab (by linarith)
    have sl : (b-a)*speed b ≤ U b-U a := by
      dsimp [U,speed]
      nlinarith only [mul_nonneg (sq_nonneg (b-a)) (show 0≤a^2+2*a*b+3*b^2-2 by nlinarith only [aa,bb,cross])]
    have cross2 : b*b ≤ b*t := mul_le_mul_of_nonneg_left bt (by linarith)
    have tt := mul_self_le_mul_self (by linarith : 0≤b) bt
    have dec : speed t ≤ speed b := by
      dsimp [speed]
      nlinarith only [mul_nonneg (sub_nonneg.mpr bt) (show 0≤b^2+b*t+t^2-1 by nlinarith only [bb,cross2,tt])]
    have tail : 1-U t ≤ (1-t)*speed t := by
      dsimp [U,speed]
      nlinarith only [mul_nonneg (sq_nonneg (1-t)) (show 0≤(1+t)*(3*t-1) by apply mul_nonneg <;> linarith)]
    have mult := mul_lt_mul_of_pos_right ih ta
    have more := mul_le_mul_of_nonneg_left dec (sub_nonneg.mpr ab)
    rw [Nat.add_succ,U_step,U_step,U_step]
    change 10*(1-U t) < U b-U a
    change (10*(1-t))*speed t < (b-a)*speed t at mult
    linarith only [mult,more,sl,tail]

end MinimaxBinary

namespace MinimaxBinary
noncomputable def P (z : ℝ) := U (U z)^2-2*U z^2+z^2
noncomputable def Q (z : ℝ) := U (U z)-2*U z+z
noncomputable def score (w z : ℝ) := 2*w*P z-Q z
noncomputable def mixPoly : List ℕ → ℝ → ℝ
  | [] , _ => 0
  | [n], _ => n
  | n::m::l, t => (n:ℝ)*(1-t)+t*mixPoly (m::l) t

private theorem mix_nonneg (s : List ℕ) (t : ℝ) (hl : 0≤t) (hr : t≤1) : 0 ≤ mixPoly s t := by
  induction s with
  | nil => exact le_rfl
  | cons a l ih =>
    cases l with
    | nil => exact Nat.cast_nonneg _
    | cons b tail =>
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr hr)) (mul_nonneg hl ih)

private theorem left_factor {z : ℝ} (hz : r ≤ z) (h1 : z ≤ 1) : 0 ≤ U z-z := by
  have hz0 : 0≤z := by linarith [r_bounds.1]
  have e := mul_self_le_mul_self (by linarith [r_bounds.1] : 0≤r) hz
  have h : 0≤z^2+z-1 := by nlinarith only [r_eq,hz,e]
  dsimp [U]
  nlinarith only [mul_nonneg (mul_nonneg hz0 (sub_nonneg.mpr h1)) h]

private theorem piece0 (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) :
    0 ≤ score (3/5) z := by
  let t := (z-(3/5))/(1/5)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0x1def8f0f82bda5865,0x9ffc4c8c9acaa55d7,0x72603180ee670d8c5,0x9d4676e575b2d88a,0x602a76d6d67ba9fc,0x1bb34b42ccd2c4d58,0x1faf4785472231b53,0x1d33080886ca50079,0x1c53893ea9d547eab,0x1c76b73eaf9a49a50,0x1c923d0b46737047e,0x1c93c91871477fa2a,0x1c91f40d9db5ecf45,0x1c91898671a55f0d3,0x1c9192d1a8e59e36b,0x1c9199cb88b25ce13,0x1c919a86e86cfa45d,0x1c919a6068897b0b5,0x1c919a5440a042471,0x1c919a538453c970f,0x1c919a53b3ee083af,0x1c919a53be761bd0f,0x1c919a53bf181e8b9,0x1c919a53bf0824a49,0x1c919a53bf0443b2d,0x1c919a53bf03ea4db,0x1c919a53bf03e5d53,0x1c919a53bf03e5b5b,0x1c919a53bf03e5b55]

  have ident : (0xa18f07d736b90be55:ℝ)*score (3/5) z = (U z-z)*mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mul_nonneg (left_factor hzr (by linarith)) (mix_nonneg co t ht ht')]
private theorem piece1 (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) :
    0 ≤ score (1) z := by
  let t := (z-(3/5))/(1/5)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0x158d9130850e4e5c1,0x3f8e88f56f1827727,0x265697c1e6189201d,0x255ceff9e6366446,0x1ecc57e233bf8dc4,0x9647633c0941ea80,0xab5c9047c6b49c4f,0x9de8163b11c19ec1,0x993a235c15d9761b,0x99f63d05a9818794,0x9a892fb22bae3776,0x9a91734d0c290372,0x9a87add5a86cea51,0x9a8575af6814a02b,0x9a85a7408ec09bb3,0x9a85cc753859e9eb,0x9a85d05c8c3d3159,0x9a85cf8f377fe021,0x9a85cf4e62a406b5,0x9a85cf4a7661823f,0x9a85cf4b7442d11f,0x9a85cf4bac6de43f,0x9a85cf4bafcdf2cd,0x9a85cf4baf78bdfd,0x9a85cf4baf640e49,0x9a85cf4baf623183,0x9a85cf4baf6219ab,0x9a85cf4baf621903,0x9a85cf4baf621901]

  have ident : (0x204fce5e3e2502611:ℝ)*score (1) z = (U z-z)*mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mul_nonneg (left_factor hzr (by linarith)) (mix_nonneg co t ht ht')]
theorem low_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : r≤z) (hb : z≤4/5) :
    0 ≤ score w z := by
  have h0 := piece0 z (r_bounds.1.trans ha) hb ha
  have h1 := piece1 z (r_bounds.1.trans ha) hb ha
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

private theorem piece2 (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) :
    1/100 ≤ score (3/5) z := by
  let t := (z-(17/25))/(1/10)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0x2fa2b287a8061a5de9286ea63046e4968f4a60000000,0x1a271e17d5105fd16373c742b0710ce2bd51920000000,0x15d4417ba9f9fa9053c7bf3a4a40ce351d00ee0000000,0x6d1b05cb7122e526c11fb0b25e086942074c60000000,0x634e7118bf73d318faa6bb99510a3a3357a7d0000000,0x82153c1e96ce733c76a60087d0b2828444f3d0000000,0x857f0dda067dc49e6239dc023cd3a81acf1250000000,0x83f12a76cfaf86e8dbfb398c0c06ff0123bf10000000,0x83b09f3768aa4923cae7a8b32f7532bbc04a1c000000,0x83bcaa9cef4eb50a9366600c88a18dd26db2bc000000,0x83bfad281402a1e7abdd10782fd507793428ce000000,0x83bf7ed1f1d7bb425cdc70aa81d80df8fd48cf000000,0x83bf6546a115064385d75342c0252871429674e00000,0x83bf645a48cbe268a3c003c58b0fab334a0403e00000,0x83bf64d90e765e0825f834dbf53124a5f00bfbc00000,0x83bf64e95c00a1d63439e9a52482a69a7346d9100000,0x83bf64e8afe1f87a9738b5749d4bb233be17a3dc8000,0x83bf64e860ab182449474d94ac13942da31c4bdc8000,0x83bf64e85b89f2f489224ff4ca5eb71cb9546efc8000,0x83bf64e85bf8f6d987e0223a506e384cd76001cc8000,0x83bf64e85c10108e825a8dcb6b4dd6c087b6889e8000,0x83bf64e85c112931ad5b1a015df8e6a59e4072d68000,0x83bf64e85c1115b25c538cf841a3ba88d4c4a6e78000,0x83bf64e85c1112408cdd3b59c401c582bf3c0f630000,0x83bf64e85c1112126395245e99809502219a85eac800,0x83bf64e85c111212b02860ec092782baf3abd0d54800,0x83bf64e85c111212e3b48159bb81b76169216c64c000,0x83bf64e85c111212e77d073cb25b3b710b6276623c00,0x83bf64e85c111212e7a56d9188815b9de910c1eba680,0x83bf64e85c111212e7a683e43d32020c8dda472f8a80,0x83bf64e85c111212e7a688b4eecd0d198ef212ef5900,0x83bf64e85c111212e7a688c1815a7d4d05208bebaec0,0x83bf64e85c111212e7a688c190250594c9331cf27d43]

  have ident : (0x3cc589c71ff0e422a2fbd1938e517bde894d8280000000:ℝ)*(score (3/5) z-(1/100)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mix_nonneg co t ht ht']
private theorem piece3 (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) :
    1/100 ≤ score (1) z := by
  let t := (z-(17/25))/(1/10)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0x409f6c1701a074a0560d609a3d064f62beeee0000000,0xd7957b7a556eefcfb3c9e53c49373a032ec0a0000000,0x9c3e12e2ab2d1518c7b46727d0d4ff337c5de0000000,0x41f2410a765f56383d2a0668b8a2aeafdec160000000,0x425c79ce36028302a17071a766fbe29fb84490000000,0x4daae106013d6e0877ccd411f02fb9bf723c90000000,0x4ec5b3d9a23eceb69d89c346d38f7b4723cf90000000,0x4e3986452bb57a65f4e7f828789105597f2e10000000,0x4e2378a2b9883b21c2871e75e828626bc89128000000,0x4e278c53dc5420c3d6aef6bb0fef5899a89048000000,0x4e28902ab63dbac5ad2efdc3784b8f6b7e7ae2000000,0x4e2880d625a7168927363f164f024ce4472007000000,0x4e28784fb66332f6cb10100f0236166e81e0a0600000,0x4e287800954508f7fb91d64a4437f1c9be6d0b600000,0x4e28782ad2ed7140e9d92b267031f286537ab6c00000,0x4e2878304202b74d5aaf2ee77908def1ee64d7500000,0x4e28783008a2ef20f757c36b6f59b0aa219bf07e8000,0x4e28782fee3b4f0432b1f620c99c5152c348287e8000,0x4e28782fec8597f447faf6eb7e6007a2755adede8000,0x4e28782fecaa99409ce4e7ad55ba8807d4b40fce8000,0x4e28782fecb24c7cf0630b885eafbcd90f7b92148000,0x4e28782fecb2aa08a9633a4504e8c2256c54357c8000,0x4e28782fecb2a388e3b60b41fb7708c67e8046d78000,0x4e28782fecb2a262f3e3f00d26ebb719cca814560000,0x4e28782fecb2a25390cbe86418c0a6eeed723bd89800,0x4e28782fecb2a253aa5251e8934da0d73377ff7c1800,0x4e28782fecb2a253bb810762796bb2640549de014000,0x4e28782fecb2a253bcc3deae21098913e60a36ab1400,0x4e28782fecb2a253bcd1561fbdc0e922da99a52e3780,0x4e28782fecb2a253bcd1b2e5f9fbcb47bc3226ef8380,0x4e28782fecb2a253bcd1b480dfda244c11e4c02f7300,0x4e28782fecb2a253bcd1b48510b3f45d3949932e3a40,0x4e28782fecb2a253bcd1b48515a221ca7aa518db29c1]

  have ident : (0xc2781f49ffcfa6d53cbf6b71c76b25fb50f8080000000:ℝ)*(score (1) z-(1/100)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mix_nonneg co t ht ht']
theorem middle_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : 17/25≤z) (hb : z≤39/50) :
    1/100 ≤ score w z := by
  have h0 := piece2 z ha hb
  have h1 := piece3 z ha hb
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

private theorem piece4 (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 9/10) :
    -1/10 ≤ score (3/5) z := by
  let t := (z-(4/5))/(1/10)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0x162d38f837d86c7152e40000000,0xefaba786733d33172200000000,0x8f61636e24290a3aef40000000,0xac2ac27fddf5d133ed40000000,0xc83fa3ee9b3e39bf2d30000000,0xc8905555e07d67b1b630000000,0xc697e841130986cf6060000000,0xc687fb25c402a53a9fa0000000,0xc69faf18402d9121069d000000,0xc6a0476cf4e187d4825d000000,0xc69f2fe34dfd075f6b29000000,0xc69f1aa08ca5c2b51151000000,0xc69f2395c60b1c22ef4ec00000,0xc69f252b27ac29a2656bc00000,0xc69f251864e000f0a589700000,0xc69f250ce27bc3bd1fa0b00000,0xc69f250bf14a0f4f7924de8000,0xc69f250c0772c48988aade8000,0xc69f250c0d6988efa7d73e8000,0xc69f250c0dcbe0d5e5551e8000,0xc69f250c0dc640d88069218000,0xc69f250c0dc4bfef53facd8000,0xc69f250c0dc4a307dedbadc000,0xc69f250c0dc4a2a9f2289cc000,0xc69f250c0dc4a2cb1411eb5400,0xc69f250c0dc4a2ced2e38a5400,0xc69f250c0dc4a2cf0dfaeb0400,0xc69f250c0dc4a2cf1070fd6400,0xc69f250c0dc4a2cf1083901900,0xc69f250c0dc4a2cf1083f2c500,0xc69f250c0dc4a2cf1083f42640,0xc69f250c0dc4a2cf1083f42940,0xc69f250c0dc4a2cf1083f42943]

  have ident : (0xc5371912364ce3056c280000000:ℝ)*(score (3/5) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mix_nonneg co t ht ht']

private theorem piece5 (z : ℝ) (ha : 9/10 ≤ z) (hb : z ≤ 1) :
    -1/10 ≤ score (3/5) z := by
  let t := (z-(9/10))/(1/10)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0xc69f250c0dc4a2cf1083f42943,0x4f9b683a82bdd19175b4bc9423,0xd4eec55f727655ac40f42db6b3,0x140768ae0d6327fe36183b2b4d3,0x1443dbd765e375bc0bded92387b,0x13bd0bfaf267292eb4dbee055db,0x13b4ff1a9624df7ba20f34d7b0b,0x13b98b64231078c5c795031c9ab,0x13b8e15f391df6029f7cc21073f,0x13b89bfc8be1622bbf02cde229f,0x13b8aefa5e92d4222993850272f,0x13b8b60b5516004041349e1e6cf,0x13b8b606eceb83e8421440955e7,0x13b8b5be797a48d8c36fe1807c7,0x13b8b5b442f309de8085d2aba77,0x13b8b5b4b54f74975a35350f297,0x13b8b5b4fdef08d1f97c1fe2129,0x13b8b5b505abbb385d5a506bfc9,0x13b8b5b5058fe25fefd7289bdf9,0x13b8b5b50571bf64f12733b1e59,0x13b8b5b5056e381c2adee3cb6f1,0x13b8b5b5056e12f0159b035a111,0x13b8b5b5056e16000025fd0f521,0x13b8b5b5056e16a4092cf971301,0x13b8b5b5056e16b2d083230af15,0x13b8b5b5056e16b3b3bd92b1235,0x13b8b5b5056e16b3bdaed267ce5,0x13b8b5b5056e16b3be01f1db6c5,0x13b8b5b5056e16b3be03f6c79ed,0x13b8b5b5056e16b3be03ffe388d,0x13b8b5b5056e16b3be03ffffc9d,0x13b8b5b5056e16b3be03ffffffd,0x13b8b5b5056e16b3be040000000]

  have ident : (0xc5371912364ce3056c280000000:ℝ)*(score (3/5) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mix_nonneg co t ht ht']
private theorem piece6 (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 17/20) :
    -1/10 ≤ score (1) z := by
  let t := (z-(4/5))/(1/20)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0x4c635ee09272b6cba94000000000000000,0x323765acb324739795a000000000000000,0x28e053886ec9e6de175000000000000000,0x2a8ed1328c5ddcb1501000000000000000,0x2b3c2defbeb3cb76207300000000000000,0x2b3cb57ff43aa5b695fb00000000000000,0x2b39d4c0c89896387691c0000000000000,0x2b39c7582f3381101f4440000000000000,0x2b39cf707bec0f0dc127a5000000000000,0x2b39cf8f68d0cd7bbc3205000000000000,0x2b39cf784079209713c50c000000000000,0x2b39cf775c2f5c8823629d000000000000,0x2b39cf778bd39ba9def087ec0000000000,0x2b39cf77900b830cf50ebc340000000000,0x2b39cf778ff27a5905dd17d7c000000000,0x2b39cf778feace0a5abf43fc4000000000,0x2b39cf778fea7da4681866586480000000,0x2b39cf778fea8155dba213996480000000,0x2b39cf778fea81d516aa96326c80000000,0x2b39cf778fea81d92fa9836d0080000000,0x2b39cf778fea81d911a99152c090000000,0x2b39cf778fea81d90da72386efb0000000,0x2b39cf778fea81d90d80999570db000000,0x2b39cf778fea81d90d805af7a425000000,0x2b39cf778fea81d90d806602f1e9dc0000,0x2b39cf778fea81d90d8066a2bf845c0000,0x2b39cf778fea81d90d8066a7ac21c00000,0x2b39cf778fea81d90d8066a7c662840000,0x2b39cf778fea81d90d8066a7c6c5927000,0x2b39cf778fea81d90d8066a7c6c6999000,0x2b39cf778fea81d90d8066a7c6c69b6700,0x2b39cf778fea81d90d8066a7c6c69b6900,0x2b39cf778fea81d90d8066a7c6c69b6901]

  have ident : (0x27716b6a0adc2d677c08000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mix_nonneg co t ht ht']

private theorem piece7 (z : ℝ) (ha : 17/20 ≤ z) (hb : z ≤ 9/10) :
    -1/10 ≤ score (1) z := by
  let t := (z-(17/20))/(1/20)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0x2b39cf778fea81d90d8066a7c6c69b6901,0x611e251e5f76cfab188d720654e29b921,0x5b05f4132209fc8e6e3e9b6172ccbd211,0x9dffb7bbb599668ad9dfc8641ad04c771,0xa652fa8ffe47452d621112dcdb0f9c0e9,0xa5515f2be510e3bd7c6c12d330147e789,0xa52b050e20511ff340e2b65c5da786659,0xa52dcb05c11617aa9874927d909943839,0xa52e1a920e716cdd37133d782f511ec55,0xa52e0e2c1bf5e4c371f2879a52b2e61f5,0xa52e0d204c3aff188b32efbdfb672fde5,0xa52e0d4544c1f944c8ed2e3a2befbb1c5,0xa52e0d4a2825b197d1df4eb12969d3e0d,0xa52e0d4a1bab68f448b393ad44658ca2d,0xa52e0d4a11946247c3f6d9675104e027d,0xa52e0d4a1105282c67207c7113b9e36dd,0xa52e0d4a11098cfb14f530992c44a2423,0xa52e0d4a110a73d11f3c2c66236c70283,0xa52e0d4a110a7dabdb59096523b1c00d3,0xa52e0d4a110a7d84d7a621af2aa8316f3,0xa52e0d4a110a7d7b92e83994c3794813b,0xa52e0d4a110a7d7b219f2235af8d9af1b,0xa52e0d4a110a7d7b2008e2af40daf610b,0xa52e0d4a110a7d7b2024d887eff8ef0ab,0xa52e0d4a110a7d7b2026fbc1b068166c7,0xa52e0d4a110a7d7b2027105467988daa7,0xa52e0d4a110a7d7b202710d99a4cf2777,0xa52e0d4a110a7d7b202710dc07a9ad017,0xa52e0d4a110a7d7b202710dc0febbdf8f,0xa52e0d4a110a7d7b202710dc0fffde6ef,0xa52e0d4a110a7d7b202710dc0fffffddf,0xa52e0d4a110a7d7b202710dc0ffffffff,0xa52e0d4a110a7d7b202710dc100000000]

  have ident : (0x27716b6a0adc2d677c08000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mix_nonneg co t ht ht']

private theorem piece8 (z : ℝ) (ha : 9/10 ≤ z) (hb : z ≤ 73/80) :
    -1/10 ≤ score (1) z := by
  let t := (z-(9/10))/(1/80)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0xa52e0d4a110a7d7b202710dc1000000000000000000000000,0x469aa7d1ce2089ec5d4261235000000000000000000000000,0x55264dac90201aeaa8e40890dc00000000000000000000000,0x5684e4896adb771db0eef6c8d700000000000000000000000,0x5686608fb56b40f8e37751bf5838000000000000000000000,0x5685f7d68d9b753875a06a1f441c000000000000000000000,0x5685f6e923edd5fcdd77d89b4af8400000000000000000000,0x5685f6f63557ddece5825d513e5ab00000000000000000000,0x5685f6f606c10f9f30491d6e5be14dc000000000000000000,0x5685f6f603f45b241591dcc72fbf600000000000000000000,0x5685f6f6040d80f766b95742ef658b0c00000000000000000,0x5685f6f6040eace1b8cb8c530d1ee50b00000000000000000,0x5685f6f6040eacc5c85962a47c0b5e3008000000000000000,0x5685f6f6040eac9574717ca58638ea221c000000000000000,0x5685f6f6040eac949a8a6f8896c82d1b0a400000000000000,0x5685f6f6040eac949bbb62a5dcfcdc0968f00000000000000,0x5685f6f6040eac949bd397d688623c03a9e86000000000000,0x5685f6f6040eac949bd3ea5df7510ff05a522000000000000,0x5685f6f6040eac949bd3ea38d6307dec253ca400000000000,0x5685f6f6040eac949bd3ea33d05bfe242715a500000000000,0x5685f6f6040eac949bd3ea33bd8a7a02a56b8288000000000,0x5685f6f6040eac949bd3ea33bd71b1f4782b36f4000000000,0x5685f6f6040eac949bd3ea33bd71f34803c0060ec00000000,0x5685f6f6040eac949bd3ea33bd71f4fd7127fc69100000000,0x5685f6f6040eac949bd3ea33bd71f5025e44b4f1a5c000000,0x5685f6f6040eac949bd3ea33bd71f50267bc7998928000000,0x5685f6f6040eac949bd3ea33bd71f50267c9bb42db6400000,0x5685f6f6040eac949bd3ea33bd71f50267c9c91d6ea900000,0x5685f6f6040eac949bd3ea33bd71f50267c9c9283394b8000,0x5685f6f6040eac949bd3ea33bd71f50267c9c92839a754000,0x5685f6f6040eac949bd3ea33bd71f50267c9c92839a9aec00,0x5685f6f6040eac949bd3ea33bd71f50267c9c92839a9af500,0x5685f6f6040eac949bd3ea33bd71f50267c9c92839a9af501]

  have ident : (0x27716b6a0adc2d677c080000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mix_nonneg co t ht ht']

private theorem piece9 (z : ℝ) (ha : 73/80 ≤ z) (hb : z ≤ 37/40) :
    -1/10 ≤ score (1) z := by
  let t := (z-(73/80))/(1/80)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0x5685f6f6040eac949bd3ea33bd71f50267c9c92839a9af501,0x1929810eab7a27328d53ed352d2bb1adb20b91b03c032f421,0x2bd5af8df2d6f20e6b9193184a20379f93edb74a4ea481311,0x2d360e7a7a0485cfd14dcbeff17fc950a5f7bc4b841be7d71,0x2d3572b525fdbb7e72ec420dd3b458c79fabe16873f89b6e9,0x2d3505727aee12582b191d54607b21b9550e8092c0b47b089,0x2d3504da9e397754cf074d4fe46688b524734bf63282ef959,0x2d3504e5e36e5cf9f3f1c8f928ef068eb0c763ae706a47439,0x2d3504e5a0d0f7af6ff8c335d383b98859a68078282072c55,0x2d3504e59f3f8743b94a2ec4c29cbd67485e44f721a42f4f5,0x2d3504e59f654fb3d51737f2b2a7ef2fc664f43f3389f16e5,0x2d3504e59f666a67832a598ccefe0f635d323739eb1119bc5,0x2d3504e59f66678caca673ac298673f8cbd71a9489d30b00d,0x2d3504e59f666751231c251c318348d4cdaab14f1fd60532d,0x2d3504e59f6667506744d204ba0496c2b3ff54499a17dc57d,0x2d3504e59f6667506a24293249b47ac6a31d6295bbd4dfedd,0x2d3504e59f6667506a41aec1ed0bdac9d16044f9b0a888023,0x2d3504e59f6667506a41fafc2f5df24b85dbb449f956f5b83,0x2d3504e59f6667506a41fa692f6e1cf47ebb9b576bc5c9bd3,0x2d3504e59f6667506a41fa629eae901107573c5ace60240f3,0x2d3504e59f6667506a41fa628a1c3b9ae56210ec998f45b3b,0x2d3504e59f6667506a41fa628a0ae9dbe79c63a950175121b,0x2d3504e59f6667506a41fa628a0b582412021e23ab104120b,0x2d3504e59f6667506a41fa628a0b5a5b5cdecf6675f9e2cab,0x2d3504e59f6667506a41fa628a0b5a614823cc39a68b1fec7,0x2d3504e59f6667506a41fa628a0b5a615307c6e46c0a4b3a7,0x2d3504e59f6667506a41fa628a0b5a6153168edaac64b3277,0x2d3504e59f6667506a41fa628a0b5a6153169dec9091cc617,0x2d3504e59f6667506a41fa628a0b5a6153169df809a34dd8f,0x2d3504e59f6667506a41fa628a0b5a6153169df80ffd931ef,0x2d3504e59f6667506a41fa628a0b5a6153169df80fffff6df,0x2d3504e59f6667506a41fa628a0b5a6153169df80ffffffff,0x2d3504e59f6667506a41fa628a0b5a6153169df8100000000]

  have ident : (0x27716b6a0adc2d677c080000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mix_nonneg co t ht ht']

private theorem piece10 (z : ℝ) (ha : 37/40 ≤ z) (hb : z ≤ 19/20) :
    -1/10 ≤ score (1) z := by
  let t := (z-(37/40))/(1/40)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0x2d3504e59f6667506a41fa628a0b5a6153169df81,0x565e3551557c8addf1655888a0bbe0123269ed21,0x607b437afdb499c2389d195beffd99720dc81ec91,0x6b484a50e470951f7568e7b382f5ad0d546fa6771,0x6b1bf240e5de397c5e3349a1df6e1d027ba4c6b69,0x6b0df3b58b8f0f59caba510df37b207e52413ab89,0x6b0ddf8c7b2a09b177d6e891672d04b8454a5d4d9,0x6b0de411f21961de091fae734eaca3ea194fd5839,0x6b0de3c88b790f6927b4ef9b6f34fac9c532744d5,0x6b0de3c8cf7a7cda0a371abfde965647d1edd65f5,0x6b0de3c9932c7ef4e7e5d3dcdd45ad57315298a65,0x6b0de3c99a571eb6df9363d465bdd856421d6b1c5,0x6b0de3c999f544732c033635e65f5b7b6eaaa928d,0x6b0de3c999ecb8a4c2f08c26b5332e6941a271e2d,0x6b0de3c999ec981ab5b46d203da60fd3aff57eafd,0x6b0de3c999ec9a89aed0ba8fe72c50dd0e6be76dd,0x6b0de3c999ec9aabd1ffb9fd074ffb354233857a3,0x6b0de3c999ec9aac4c48dfa4d8aeba90fb6211e83,0x6b0de3c999ec9aac47cba2ae04617c7850b192053,0x6b0de3c999ec9aac4789e6d4898f4d4d3f180b6f3,0x6b0de3c999ec9aac47888e315d19fd1b8da00c0bb,0x6b0de3c999ec9aac47888d829ef99755764da7b1b,0x6b0de3c999ec9aac47888daca0aecefe8ccfd6c8b,0x6b0de3c999ec9aac47888dae0a0a2abf5649790ab,0x6b0de3c999ec9aac47888dae111926e3179910447,0x6b0de3c999ec9aac47888dae113219f3c9dac86a7,0x6b0de3c999ec9aac47888dae11325bb460f4000f7,0x6b0de3c999ec9aac47888dae11325c374bd3a9017,0x6b0de3c999ec9aac47888dae11325c380f2ae010f,0x6b0de3c999ec9aac47888dae11325c380fff602ef,0x6b0de3c999ec9aac47888dae11325c380fffffb5f,0x6b0de3c999ec9aac47888dae11325c380ffffffff,0x6b0de3c999ec9aac47888dae11325c38100000000]

  have ident : (0x27716b6a0adc2d677c0800000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mix_nonneg co t ht ht']

private theorem piece11 (z : ℝ) (ha : 19/20 ≤ z) (hb : z ≤ 1) :
    -1/10 ≤ score (1) z := by
  let t := (z-(19/20))/(1/20)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co := [0x6b0de3c999ec9aac47888dae11325c381,0x1c6a3e1300bf316543d610c5a5f5c6ece1,0x3ae3a4f4c5ff154d010425cb706774be51,0x3faafd3fe2d80d92655da3da9af5cb2871,0x3f380906c5d7c6949bad811b78cc724c69,0x3f1bb9a74a2ea57fedcf1875cbd9235749,0x3f1bca87d340b4662d9ef8433818be7e99,0x3f1bdfc2dbae758ec4f8df5e1f99758439,0x3f1bddb468537592a72bfda15856367cd5,0x3f1bded534340aa936937f1a9b14fd36b5,0x3f1bdf110cb592a5955c1603bdbeb6ed25,0x3f1bdf10fa23aa81e9baf9fb892bafa6c5,0x3f1bdf1022eed8dbcfef42939593c0bf8d,0x3f1bdf1010e40080804a9cdb2dd10402ed,0x3f1bdf101137e773e0abc8a905e7eeddbd,0x3f1bdf10115de46a8c3659638f24aa96dd,0x3f1bdf1011604c78e6c4e7a8dabfbe73a3,0x3f1bdf1011604b6bc41d1942087ab081c3,0x3f1bdf10116048d4c19ec97464be9b0993,0x3f1bdf10116048a6bed61b8d15aa7c91f3,0x3f1bdf10116048a588c2e003c093ee4bbb,0x3f1bdf10116048a591e1b4ddaf0c12c25b,0x3f1bdf10116048a5932dc85c4cdfd4fdcb,0x3f1bdf10116048a5933f5e5b32829844ab,0x3f1bdf10116048a5933ffbdfbd0f564c47,0x3f1bdf10116048a5933fffeb8355f422e7,0x3f1bdf10116048a5933fffffb24ff6b337,0x3f1bdf10116048a5933fffffff21afff17,0x3f1bdf10116048a5933ffffffffe2de80f,0x3f1bdf10116048a5933ffffffffffd5b2f,0x3f1bdf10116048a5933ffffffffffffd9f,0x3f1bdf10116048a5933fffffffffffffff,0x3f1bdf10116048a5934000000000000000]

  have ident : (0x27716b6a0adc2d677c08000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,mix_nonneg co t ht ht']
theorem tail_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : 4/5≤z) (hb : z≤1) :
    -1/10 ≤ score w z := by
  have h0 : -1/10 ≤ score (3/5) z := by
    by_cases h4 : z ≤ 9/10
    · exact piece4 z (by linarith) h4
    exact piece5 z (by linarith) hb
  have h1 : -1/10 ≤ score (1) z := by
    by_cases h6 : z ≤ 17/20
    · exact piece6 z (by linarith) h6
    by_cases h7 : z ≤ 9/10
    · exact piece7 z (by linarith) h7
    by_cases h8 : z ≤ 73/80
    · exact piece8 z (by linarith) h8
    by_cases h9 : z ≤ 37/40
    · exact piece9 z (by linarith) h9
    by_cases h10 : z ≤ 19/20
    · exact piece10 z (by linarith) h10
    exact piece11 z (by linarith) hb
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]
end MinimaxBinary

namespace MinimaxBinary
open Set intervalIntegral OMA.S_mo_89219

private theorem two_coords (n : ℕ) (z : ℝ) :
    distribution 2 n (z^2)=(B n z)^2 ∧ distribution 2 n (1-z)=1-B n z := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have step (x : ℝ) : distribution 2 (n+1) x = (1-(1-distribution 2 n x)^2)^2 :=
      Function.iterate_succ_apply' _ _ _
    rw [step,step,ih.1,ih.2,U_step]
    dsimp [U]
    constructor <;> ring

noncomputable def density (n : ℕ) (z : ℝ) := 2*z*(B n z)^2+1-B n z
theorem density_cont (n : ℕ) : Continuous (density n) :=
  ((((continuous_id.const_mul 2).mul ((B_cont n).pow 2)).add continuous_const).sub (B_cont n))

theorem folded (n : ℕ) : integralValue 2 n = ∫ z in r..1, density n z := by
  let f := distribution 2 n
  have cf : Continuous f := (show Continuous (fun y : ℝ => (1-(1-y)^2)^2) by fun_prop).iterate _
  have sq := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => z^2) (f':=fun z => 2*z)
    (fun z _ => by convert (hasDerivAt_id z).pow 2 using 1 <;> first | rfl | norm_num) (continuous_const.mul continuous_id).continuousOn cf
  have flip := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => 1-z) (f':=fun _ => -1)
    (fun z _ => by convert (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z) using 1 <;> first | rfl | norm_num) continuous_const.continuousOn cf
  have lo : (∫ z in r..1, 1-B n z) = ∫ x in (0:ℝ)..(1-r), f x := by
    simp only [Function.comp_apply,f,(two_coords n _).2,mul_neg_one,integral_neg,sub_self] at flip
    rw [integral_symm (a:=0) (b:=1-r)] at flip
    exact neg_inj.mp flip
  have hi : (∫ z in r..1, 2*z*(B n z)^2) = ∫ x in (1-r)..1, f x := by
    simpa only [Function.comp_apply,f,(two_coords n _).1,mul_comm (B n _ ^ 2),r_eq,one_pow] using sq
  have join := integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (cf.intervalIntegrable (0:ℝ) (1-r)) (cf.intervalIntegrable (1-r) 1)
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← join,←lo,←hi,add_comm,←integral_add]
  · apply integral_congr
    intro z _
    dsimp [density]; ring
  · exact (((continuous_id.const_mul 2).mul ((B_cont n).pow _))).intervalIntegrable _ _
  · exact (continuous_const.sub (B_cont n)).intervalIntegrable _ _

noncomputable def kernel (m j : ℕ) (z : ℝ) :=
    (2*B m z*(B j z)^2-B j z)*J m z
theorem kernel_cont (m j : ℕ) : Continuous (kernel m j) :=
  (((((B_cont m).const_mul 2).mul ((B_cont j).pow 2)).sub (B_cont j)).mul (J_cont m))

/-- Integration by parts after the two-coordinate change of variables. -/
theorem primitive (n j : ℕ) :
    integralValue 2 n + (∫ z in r..1, kernel (n+j) j z) = 1-(r^4+r*(1-r)) := by
  let m := n+j
  let Z := fun z : ℝ => B j z ^ 2 * B m z ^ 2 + B j z*(1-B m z)
  let D := fun z : ℝ => density n (B j z) * J j z + kernel m j z
  have differentiates (z : ℝ) : HasDerivAt Z (D z) z := by
    have h := (((B_deriv j z).pow 2).mul ((B_deriv m z).pow 2)).add
      ((B_deriv j z).mul ((hasDerivAt_const z (1:ℝ)).sub (B_deriv m z)))
    convert h using 1 <;> try rfl
    change density n (B j z)*J j z + kernel m j z = _
    simp only [density,kernel,B_add,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,Pi.sub_apply,Pi.one_apply]
    dsimp only [m]
    ring
  have reg : Continuous D := (((density_cont n).comp (B_cont j)).mul (J_cont j)).add (kernel_cont _ _)
  have h := integral_eq_sub_of_hasDerivAt (a:=r) (b:=1) (fun z _ => differentiates z) (reg.intervalIntegrable _ _)
  change (∫ z in r..1, density n (B j z)*J j z + kernel m j z) = Z 1-Z r at h
  rw [integral_add (f:=fun z => density n (B j z)*J j z) (g:=kernel m j)
      ((((density_cont n).comp (B_cont j)).mul (J_cont j)).intervalIntegrable _ _) ((kernel_cont m j).intervalIntegrable _ _)] at h
  have sub := integral_comp_mul_deriv (a:=r) (b:=1) (g:=density n)
    (fun z _ => B_deriv j z) (J_cont j).continuousOn (density_cont n)
  simp only [B_r,B_one,Function.comp_apply] at sub
  rw [sub,←folded] at h
  dsimp [Z] at h
  simp only [B_one,B_r,one_pow,mul_one,sub_self,mul_zero,add_zero] at h
  linarith only [h,show r^2*r^2=r^4 by ring]

theorem gap_identity (n : ℕ) :
    2*integralValue 2 (n+1)-integralValue 2 n-integralValue 2 (n+2) =
      ∫ z in r..1, (2*B (n+2) z*(U (U z)^2-2*U z^2+z^2) -
        (U (U z)-2*U z+z))*J (n+2) z := by
  let m := n+2
  have a := primitive n 2
  have b := primitive (n+1) 1
  have c := primitive (n+2) 0
  have cf (j : ℕ) := (kernel_cont m j).intervalIntegrable (μ:=MeasureTheory.volume) r 1
  have eq : (∫ z in r..1, (2*B m z*(U (U z)^2-2*U z^2+z^2) -
      (U (U z)-2*U z+z))*J m z) =
      (∫ z in r..1, kernel m 2 z) + (∫ z in r..1, kernel m 0 z) - 2*(∫ z in r..1, kernel m 1 z) := by
    have p (z : ℝ) : (2*B m z*(U (U z)^2-2*U z^2+z^2) -
      (U (U z)-2*U z+z))*J m z = kernel m 2 z + kernel m 0 z - 2*kernel m 1 z := by
      dsimp only [kernel]
      change _ = (2*B m z*(U (U z))^2-U (U z))*J m z+
        (2*B m z*z^2-z)*J m z-2*((2*B m z*(U z)^2-U z)*J m z)
      ring
    simp_rw [p]
    rw [integral_sub ((cf 2).add (cf 0)) ((cf 1).const_mul _),integral_add (cf 2) (cf 0),integral_const_mul]
  change _ = ∫ z in r..1, (2*B m z*(U (U z)^2-2*U z^2+z^2) - (U (U z)-2*U z+z))*J m z
  rw [eq]
  change integralValue 2 n + _ = _ at a
  change integralValue 2 (n+1) + (∫ z in r..1, kernel m 1 z) = _ at b
  change integralValue 2 (n+2) + (∫ z in r..1, kernel m 0 z) = _ at c
  dsimp only [m] at *
  linarith only [a,b,c]

end MinimaxBinary

namespace MinimaxBinary
open Set intervalIntegral OMA.S_mo_89219

theorem binary_gap (n : ℕ) (hn : 1 ≤ n) :
    integralValue 2 (n+2)-integralValue 2 (n+1) < integralValue 2 (n+1)-integralValue 2 n := by
  let m := n+2
  let F := fun z => score (B m z) z * J m z
  have contP : Continuous P := by
    have uc : Continuous U := by unfold U; fun_prop
    exact ((((uc.comp uc).pow 2).sub ((uc.pow 2).const_mul 2)).add (continuous_id.pow 2))
  have contQ : Continuous Q := by
    have uc : Continuous U := by unfold U; fun_prop
    exact (((uc.comp uc).sub (uc.const_mul 2)).add continuous_id)
  have cont : Continuous F :=
    (((((B_cont m).const_mul 2).mul contP).sub contQ).mul (J_cont m))
  have bound (a b v : ℝ) (ha : r≤a) (hab : a≤b) (hb : b≤1)
      (score_bound : ∀ z ∈ Icc a b, v ≤ score (B m z) z) :
      v*(B m b-B m a) ≤ ∫ z in a..b, F z := by
    have est := integral_mono_on (μ:=MeasureTheory.volume) (f:=fun z => v*J m z) (g:=F) hab
      (((J_cont m).const_mul _).intervalIntegrable _ _) (cont.intervalIntegrable _ _)
      (fun z hz => mul_le_mul_of_nonneg_right (score_bound z hz) (J_nonneg m ⟨ha.trans hz.1,hz.2.trans hb⟩))
    rw [integral_const_mul, integral_eq_sub_of_hasDerivAt (fun z _ => B_deriv m z) ((J_cont m).intervalIntegrable _ _)] at est
    exact est
  have start := bound r (17/25) 0 le_rfl r_bounds.2 (by norm_num) (fun z hz =>
    low_score _ _ (B_mem m ⟨hz.1,by linarith [hz.2]⟩).1 (B_mem m ⟨hz.1,by linarith [hz.2]⟩).2 hz.1 (by linarith [hz.2]))
  have main := bound (17/25) (39/50) (1/100) r_bounds.2 (by norm_num) (by norm_num) (fun z hz =>
    middle_score _ _ (B_mem m ⟨r_bounds.2.trans hz.1,by linarith [hz.2]⟩).1
      (B_mem m ⟨r_bounds.2.trans hz.1,by linarith [hz.2]⟩).2 hz.1 hz.2)
  have extra := bound (39/50) (4/5) 0 (by linarith [r_bounds.2]) (by norm_num) (by norm_num) (fun z hz =>
    low_score _ _ (B_mem m ⟨by linarith [r_bounds.2,hz.1],by linarith [hz.2]⟩).1
      (B_mem m ⟨by linarith [r_bounds.2,hz.1],by linarith [hz.2]⟩).2 (by linarith [r_bounds.2,hz.1]) hz.2)
  have last := bound (4/5) 1 (-1/10) (by linarith [r_bounds.2]) (by norm_num) le_rfl (fun z hz =>
    tail_score _ _ (B_mem m ⟨by linarith [r_bounds.2,hz.1],hz.2⟩).1
      (B_mem m ⟨by linarith [r_bounds.2,hz.1],hz.2⟩).2 hz.1 hz.2)
  have split (x y z : ℝ) := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (cont.intervalIntegrable x y) (cont.intervalIntegrable y z)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have em : 3+k=m := by dsimp [m];omega
  have sep := separation k
  rw [em] at sep
  rw [B_one] at last
  have pos : 0 < ∫ z in r..1, F z := by
    linarith only [start,main,extra,last,sep,split r (17/25) (39/50),split r (39/50) (4/5),split r (4/5) 1]
  have identity := gap_identity n
  change _ = ∫ z in r..1, F z at identity
  linarith only [identity,pos]

end MinimaxBinary


namespace MinimaxArity
open Set MeasureTheory intervalIntegral OMA.S_mo_89219

noncomputable def U (k : ℕ) (z : ℝ) := 1-(1-z^(k+1))^(k+1)
noncomputable def B (k n : ℕ) := (U k)^[n]
noncomputable def v (k : ℕ) (z : ℝ) := (k+1:ℕ)*z^k
noncomputable def speed (k : ℕ) (z : ℝ) := ((k+1:ℕ):ℝ)^2*(z*(1-z^(k+1)))^k
noncomputable def J (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun z => speed k (B k n z)*J k n z

theorem pow_deriv (k : ℕ) (z : ℝ) : HasDerivAt (fun y : ℝ => y^(k+1)) (v k z) z := by
  convert (hasDerivAt_id z).pow (k+1) using 1 <;> first | rfl | simp [v]
theorem U_deriv (k : ℕ) (z : ℝ) : HasDerivAt (U k) (speed k z) z := by
  have h := (hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_const z (1:ℝ)).sub (pow_deriv k z)).pow (k+1))
  convert h using 1 <;> try rfl
  simp [speed,v,mul_pow]
  ring
theorem U_cont (k : ℕ) : Continuous (U k) := by unfold U; fun_prop
theorem U_step (k n : ℕ) (z : ℝ) : B k (n+1) z=U k (B k n z) := Function.iterate_succ_apply' _ _ _
theorem B_add (k i n : ℕ) (z : ℝ) : B k i (B k n z)=B k (i+n) z :=
  (Function.iterate_add_apply _ _ _ _).symm
theorem U_r {k : ℕ} {r : ℝ} (hr : r^(k+1)=1-r) : U k r=r := by simp [U,hr]
theorem U_one (k : ℕ) : U k 1=1 := by simp [U]
theorem B_r (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) : B k n r=r := by
  induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_r hr]
theorem B_one (k n : ℕ) : B k n 1=1 := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_one]
theorem B_cont (k n : ℕ) : Continuous (B k n) := (U_cont k).iterate _
theorem J_cont (k n : ℕ) : Continuous (J k n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ((show Continuous (speed k) by unfold speed; fun_prop).comp (B_cont k n)).mul ih
theorem B_deriv (k n : ℕ) (z : ℝ) : HasDerivAt (B k n) (J k n z) z := by
  induction n with
  | zero => exact hasDerivAt_id _
  | succ n ih =>
    rw [show B k (n+1) = U k ∘ B k n from funext (U_step k n)]
    exact (U_deriv k (B k n z)).comp z ih
theorem U_le (k : ℕ) {x y : ℝ} (hx : 0≤x) (xy : x≤y) (hy : y≤1) : U k x≤U k y := by
  have h : y^(k+1) ≤ 1 := pow_le_one₀ (hx.trans xy) hy
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_sub_left (pow_le_pow_left₀ hx xy _) 1) _) 1
theorem B_mem (k n : ℕ) {r z : ℝ} (hr₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z ∈ Icc r 1) :
    B k n z ∈ Icc r 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [U_step]
    exact ⟨U_r hr ▸ U_le k hr₀ ih.1 ih.2,U_one k ▸ U_le k (hr₀.trans ih.1) ih.2 le_rfl⟩
theorem B_order (k n : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    B k n x≤B k n y := by
  induction n with
  | zero => exact xy
  | succ n ih =>
    rw [U_step,U_step]
    exact U_le k (h₀.trans (B_mem k n h₀ hr ⟨hx,xy.trans hy⟩).1) ih (B_mem k n h₀ hr ⟨hx.trans xy,hy⟩).2
theorem B_lt_one (k n : ℕ) {r z : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : r≤z) (z1 : z<1) :
    B k n z < 1 := by
  induction n with
  | zero => exact z1
  | succ n ih =>
    rw [U_step,U]
    have h := pow_lt_one₀ (h₀.trans (B_mem k n h₀ hr ⟨hz,z1.le⟩).1) ih (Nat.succ_ne_zero k)
    exact sub_lt_self _ (pow_pos (sub_pos.mpr h) (k+1))
theorem J_nonneg (k n : ℕ) {r z : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z ∈ Icc r 1) : 0 ≤ J k n z := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    have ⟨lx,ux⟩ := B_mem k n h₀ hr hz
    have hs := pow_nonneg (mul_nonneg (h₀.trans lx) (sub_nonneg.mpr (pow_le_one₀ (n:=k+1) (h₀.trans lx) ux))) k
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hs) ih

end MinimaxArity

namespace MinimaxArity
open Set intervalIntegral OMA.S_mo_89219
theorem two_coords (k n : ℕ) (z : ℝ) :
    distribution (k+1) n (z^(k+1))=(B k n z)^(k+1) ∧ distribution (k+1) n (1-z)=1-B k n z := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have step (x : ℝ) : distribution (k+1) (n+1) x = (1-(1-distribution (k+1) n x)^(k+1))^(k+1) :=
      Function.iterate_succ_apply' _ _ _
    rw [step,step,ih.1,ih.2,U_step]
    simp [U]
noncomputable def density (k n : ℕ) (z : ℝ) := v k z*(B k n z)^(k+1)+1-B k n z
theorem density_cont (k n : ℕ) : Continuous (density k n) := by
  exact (((show Continuous (v k) by unfold v; fun_prop).mul ((B_cont k n).pow _)).add continuous_const).sub (B_cont k n)
theorem folded (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) : integralValue (k+1) n = ∫ z in r..1, density k n z := by
  let f := distribution (k+1) n
  have cf : Continuous f := (show Continuous (fun y : ℝ => (1-(1-y)^(k+1))^(k+1)) by fun_prop).iterate _
  have sq := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => z^(k+1)) (f':=v k)
    (fun z _ => pow_deriv k z) (show Continuous (v k) by unfold v; fun_prop).continuousOn cf
  have flip := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => 1-z) (f':=fun _ => -1)
    (fun z _ => by convert (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z) using 1 <;> first | rfl | norm_num) continuous_const.continuousOn cf
  have lo : (∫ z in r..1, 1-B k n z) = ∫ x in (0:ℝ)..(1-r), f x := by
    simp only [Function.comp_apply,f,(two_coords k n _).2,mul_neg_one,integral_neg,sub_self] at flip
    rw [integral_symm (a:=0) (b:=1-r)] at flip
    exact neg_inj.mp flip
  have hi : (∫ z in r..1, v k z*(B k n z)^(k+1)) = ∫ x in (1-r)..1, f x := by
    simpa only [Function.comp_apply,f,(two_coords k n _).1,mul_comm (B k n _ ^ (k+1)),hr,one_pow] using sq
  have join := integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (cf.intervalIntegrable (0:ℝ) (1-r)) (cf.intervalIntegrable (1-r) 1)
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← join,←lo,←hi,add_comm,←integral_add]
  · apply integral_congr; intro z _; dsimp [density];ring
  · exact ((show Continuous (v k) by unfold v; fun_prop).mul ((B_cont k n).pow _)).intervalIntegrable _ _
  · exact (continuous_const.sub (B_cont k n)).intervalIntegrable _ _

noncomputable def kernel (k m j : ℕ) (z : ℝ) :=
    (v k (B k m z)*(B k j z)^(k+1)-B k j z)*J k m z
theorem kernel_cont (k m j : ℕ) : Continuous (kernel k m j) :=
  (((((show Continuous (v k) by unfold v; fun_prop).comp (B_cont k m)).mul ((B_cont k j).pow _)).sub (B_cont k j)).mul (J_cont k m))

theorem primitive (k n j : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) :
    integralValue (k+1) n + (∫ z in r..1, kernel k (n+j) j z) = 1-(r^(k+1)*r^(k+1)+r*(1-r)) := by
  let m := n+j
  let Z := fun z : ℝ => B k j z ^ (k+1) * B k m z ^ (k+1) + B k j z*(1-B k m z)
  let D := fun z : ℝ => density k n (B k j z) * J k j z + kernel k m j z
  have differentiates (z : ℝ) : HasDerivAt Z (D z) z := by
    have h := (((pow_deriv k _).comp z (B_deriv k j z)).mul ((pow_deriv k _).comp z (B_deriv k m z))).add
      ((B_deriv k j z).mul ((hasDerivAt_const z (1:ℝ)).sub (B_deriv k m z)))
    convert h using 1 <;> try rfl
    change density k n (B k j z)*J k j z + kernel k m j z = _
    simp only [density,kernel,B_add,Function.comp_apply,Pi.sub_apply]
    dsimp only [m]
    ring
  have reg : Continuous D := (((density_cont k n).comp (B_cont k j)).mul (J_cont k j)).add (kernel_cont _ _ _)
  have h := integral_eq_sub_of_hasDerivAt (a:=r) (b:=1) (fun z _ => differentiates z) (reg.intervalIntegrable _ _)
  change (∫ z in r..1, density k n (B k j z)*J k j z + kernel k m j z) = Z 1-Z r at h
  rw [integral_add (f:=fun z => density k n (B k j z)*J k j z) (g:=kernel k m j)
      ((((density_cont k n).comp (B_cont k j)).mul (J_cont k j)).intervalIntegrable _ _) ((kernel_cont k m j).intervalIntegrable _ _)] at h
  have sub := integral_comp_mul_deriv (a:=r) (b:=1) (g:=density k n)
    (fun z _ => B_deriv k j z) (J_cont k j).continuousOn (density_cont k n)
  simp only [B_r k j hr,B_one,Function.comp_apply] at sub
  rw [sub,←folded k n hr] at h
  dsimp [Z] at h
  simpa only [B_one,B_r k _ hr,one_pow,mul_one,sub_self,mul_zero,add_zero] using h

noncomputable def score (k : ℕ) (w z : ℝ) :=
    v k w*((U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1)) - (U k (U k z)-2*U k z+z)
theorem gap_identity (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) :
    2*integralValue (k+1) (n+1)-integralValue (k+1) n-integralValue (k+1) (n+2) =
      ∫ z in r..1, score k (B k (n+2) z) z*J k (n+2) z := by
  let m := n+2
  have a := primitive k n 2 hr
  have b := primitive k (n+1) 1 hr
  have c := primitive k (n+2) 0 hr
  have cf (j : ℕ) := (kernel_cont k m j).intervalIntegrable (μ:=MeasureTheory.volume) r 1
  have eq : (∫ z in r..1, score k (B k m z) z*J k m z) =
      (∫ z in r..1, kernel k m 2 z) + (∫ z in r..1, kernel k m 0 z) - 2*(∫ z in r..1, kernel k m 1 z) := by
    have p (z : ℝ) : score k (B k m z) z*J k m z = kernel k m 2 z + kernel k m 0 z - 2*kernel k m 1 z := by
      dsimp only [kernel,score]
      change _ = (v k (B k m z)*(U k (U k z))^(k+1)-U k (U k z))*J k m z+
        (v k (B k m z)*z^(k+1)-z)*J k m z-2*((v k (B k m z)*(U k z)^(k+1)-U k z)*J k m z)
      ring
    simp_rw [p]
    rw [integral_sub ((cf 2).add (cf 0)) ((cf 1).const_mul _),integral_add (cf 2) (cf 0),integral_const_mul]
  change _ = ∫ z in r..1, score k (B k m z) z*J k m z
  rw [eq]
  change integralValue (k+1) n + _ = _ at a
  change integralValue (k+1) (n+1) + (∫ z in r..1, kernel k m 1 z) = _ at b
  change integralValue (k+1) (n+2) + (∫ z in r..1, kernel k m 0 z) = _ at c
  dsimp only [m] at *
  linarith only [a,b,c]

end MinimaxArity

namespace MinimaxArity
open Set

theorem speed_dec (k : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    speed k y ≤ speed k x := by
  rcases eq_or_lt_of_le xy with rfl|xy
  · exact le_rfl
  obtain ⟨s,hs,hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z-z^(k+2)) (fun z => 1-v (k+1) z) xy
    (by fun_prop) (fun z _ => (hasDerivAt_id z).sub (pow_deriv (k+1) z))
  have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ r) (k+1)
  have hp := pow_le_pow_left₀ h₀ (hx.trans hs.1.le) (k+1)
  have hcrit : 1 ≤ ((k+1:ℕ)+1:ℝ)*r^(k+1) := by
    rw [hr] at bern ⊢
    push_cast at *
    linarith only [bern]
  have d : 1-v (k+1) s ≤ 0 := by
    change 1-((k+1+1:ℕ):ℝ)*s^(k+1) ≤ 0
    push_cast at *
    linarith only [mul_le_mul_of_nonneg_left hp (show 0≤(k:ℝ)+1+1 by positivity),hcrit]
  have delta := (eq_div_iff (sub_ne_zero.mpr xy.ne')).mp hslope
  have nn := mul_nonpos_of_nonpos_of_nonneg d (sub_nonneg.mpr xy.le)
  have core : y*(1-y^(k+1)) ≤ x*(1-x^(k+1)) := by
    rw [pow_succ y (k+1),pow_succ x (k+1)] at delta
    linarith only [delta,nn]
  have yn := h₀.trans (hx.trans xy.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg yn (sub_nonneg.mpr (pow_le_one₀ yn hy))) core k) (sq_nonneg _)

theorem separation (k : ℕ) {r a b t γ β : ℝ} (hr₀ : 0<r) (hr : r^(k+1)=1-r)
    (ha : r≤a) (hab : a≤b) (hbt : b≤t) (ht : t<1) (hg : 0<γ) (hb : 0<β)
    (base : β*(1-B k 3 t) < γ*(B k 3 b-B k 3 a)) (n : ℕ) :
    β*(1-B k (3+n) t) < γ*(B k (3+n) b-B k (3+n) a) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let A := B k (3+n) a
    let C := B k (3+n) b
    let T := B k (3+n) t
    have ra : r≤A := (B_mem k _ hr₀.le hr ⟨ha,hab.trans (hbt.trans ht.le)⟩).1
    have ct : C≤T := B_order k _ hr₀.le hr (ha.trans hab) hbt ht.le
    have tu : T<1 := B_lt_one k _ hr₀.le hr (ha.trans (hab.trans hbt)) ht
    have ac : A<C := by
      apply lt_of_not_ge
      intro hh
      have aux := mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr hh)
      have pos := mul_nonneg hb.le (sub_nonneg.mpr tu.le)
      exact (not_lt_of_ge (aux.trans pos)) ih
    obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) ac (U_cont k).continuousOn (fun z _ => U_deriv k z)
    obtain ⟨y,hy,dy⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) tu (U_cont k).continuousOn (fun z _ => U_deriv k z)
    have dec := speed_dec k hr₀.le hr (ra.trans hx.1.le) (hx.2.le.trans (ct.trans hy.1.le)) hy.2.le
    have ypos : 0<y := hr₀.trans_le (ra.trans (ac.le.trans (ct.trans hy.1.le)))
    have sy : 0<speed k y := by
      unfold speed
      have hp := pow_lt_one₀ ypos.le hy.2 (Nat.succ_ne_zero k)
      exact mul_pos (sq_pos_of_pos (by positivity)) (pow_pos (mul_pos ypos (sub_pos.mpr hp)) k)
    have dx' := (eq_div_iff (sub_ne_zero.mpr ac.ne')).mp dx
    have dy' := (eq_div_iff (sub_ne_zero.mpr tu.ne')).mp dy
    rw [U_one] at dy'
    have order := mul_le_mul_of_nonneg_right dec (sub_nonneg.mpr ac.le)
    rw [Nat.add_succ,U_step,U_step,U_step]
    change β*(1-U k T) < γ*(U k C-U k A)
    rw [←dx',←dy']
    have strict := mul_lt_mul_of_pos_left ih sy
    change speed k y*(β*(1-T)) < speed k y*(γ*(C-A)) at strict
    linarith only [strict,mul_le_mul_of_nonneg_left order hg.le]

end MinimaxArity

namespace MinimaxArity
open Set intervalIntegral OMA.S_mo_89219

def HasBands (k : ℕ) : Prop :=
  ∃ r a b t γ β : ℝ, 0<r ∧ r^(k+1)=1-r ∧ r≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc r t, 0 ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc a b, γ ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc t 1, -β ≤ score k w z) ∧
    β*(1-B k 3 t) < γ*(B k 3 b-B k 3 a)

theorem bands_gap (k n : ℕ) (hn : 1≤n) (bands : HasBands k) :
    0 < 2*integralValue (k+1) (n+1)-integralValue (k+1) n-integralValue (k+1) (n+2) := by
  obtain ⟨r,a,b,t,γ,β,hr₀,hr,ha,ab,bt,ht,hg,hb,low,middle,tail,base⟩ := bands
  let m := n+2
  let F := fun z => score k (B k m z) z * J k m z
  have cont : Continuous F := by
    unfold F score v
    have cu := U_cont k
    have cb := B_cont k m
    have cj := J_cont k m
    fun_prop
  have bound (x y v : ℝ) (hx : r≤x) (hxy : x≤y) (hy : y≤1)
      (score_bound : ∀ z ∈ Icc x y, v ≤ score k (B k m z) z) :
      v*(B k m y-B k m x) ≤ ∫ z in x..y, F z := by
    have est := integral_mono_on (μ:=MeasureTheory.volume) (f:=fun z => v*J k m z) (g:=F) hxy
      (((J_cont k m).const_mul _).intervalIntegrable _ _) (cont.intervalIntegrable _ _)
      (fun z hz => mul_le_mul_of_nonneg_right (score_bound z hz) (J_nonneg k m hr₀.le hr ⟨hx.trans hz.1,hz.2.trans hy⟩))
    rw [integral_const_mul, integral_eq_sub_of_hasDerivAt (fun z _ => B_deriv k m z) ((J_cont k m).intervalIntegrable _ _)] at est
    exact est
  have mem {z : ℝ} (h1 : r≤z) (h2 : z≤1) := B_mem k m hr₀.le hr (show z ∈ Icc r 1 from ⟨h1,h2⟩)
  have start := bound r a 0 le_rfl ha (by linarith) (fun z hz =>
    low _ (mem hz.1 (by linarith [hz.2])) z ⟨hz.1,by linarith [hz.2]⟩)
  have main := bound a b γ ha ab (by linarith) (fun z hz =>
    middle _ (mem (ha.trans hz.1) (by linarith [hz.2])) z hz)
  have extra := bound b t 0 (ha.trans ab) bt ht.le (fun z hz =>
    low _ (mem (by linarith [hz.1]) (hz.2.trans ht.le)) z ⟨by linarith [hz.1],hz.2⟩)
  have last := bound t 1 (-β) (by linarith) ht.le le_rfl (fun z hz =>
    tail _ (mem (by linarith [hz.1]) hz.2) z hz)
  have split (x y z : ℝ) := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (cont.intervalIntegrable x y) (cont.intervalIntegrable y z)
  have sep := separation k hr₀ hr ha ab bt ht hg hb base (n-1)
  rw [show 3+(n-1)=m by dsimp [m];omega] at sep
  rw [B_one] at last
  rw [gap_identity k n hr]
  change 0 < ∫ z in r..1, F z
  linarith only [start,main,extra,last,sep,split r a b,split r b t,split r t 1]

end MinimaxArity

namespace MinimaxTernary
open MinimaxArity Set

def C {α : Type*} [Ring α] (x : α) := 1-(1-x^3)^3
def D {α : Type*} [Ring α] (x y : α) := x^2+x*y+y^2
def K {α : Type*} [Ring α] (z : α) := D z (C z) * D (1-(C z)^3) (1-z^3)
def raw {α : Type*} [Ring α] (s z : α) :=
  s*((C (C z))^3-2*(C z)^3+z^3) - (C (C z)-2*C z+z)
def factor {α : Type*} [Ring α] (s z : α) :=
  K z*(s*D (C z) (C (C z))-1)-s*D z (C z)+1

theorem raw_factor (s z : ℝ) : raw s z = (C z-z)*factor s z := by
  have dd (x y : ℝ) : y^3-x^3=(y-x)*D x y := by unfold D;ring
  have dv : C (C z)-C z=(C z-z)*K z := by
    calc
      _ = (1-z^3)^3-(1-(C z)^3)^3 := by unfold C;ring
      _ = ((1-z^3)-(1-(C z)^3))*D (1-(C z)^3) (1-z^3) := dd _ _
      _ = ((C z)^3-z^3)*D (1-(C z)^3) (1-z^3) := by ring
      _ = _ := by rw [dd];unfold K;ring
  have y := dd (C z) (C (C z))
  rw [dv] at y
  dsimp only [raw,factor]
  linear_combination s*y - s*(dd z (C z)) - dv

def directLower {α : Type*} [Ring α] (s l h : α) :=
  s*((C (C l))^3-2*(C h)^3+l^3)-(C (C h)-2*C l+h)

def factorTerm {α : Type*} [Ring α] (s l : α) := s*D (C l) (C (C l))-1
def factorLower {α : Type*} [Ring α] (s l h : α) :=
  D l (C l)*D (1-(C h)^3) (1-h^3)*factorTerm s l-s*D h (C h)+1

theorem C_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : C x ∈ Icc (0:ℝ) 1 := by
  have h := pow_le_one₀ (n:=3) hx.1 hx.2
  have h' : 1-x^3 ≤ 1 := sub_le_self _ (pow_nonneg hx.1 _)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h) h'),sub_le_self _ (pow_nonneg (sub_nonneg.mpr h) _)⟩
theorem D_nn {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : 0 ≤ D x y := by unfold D; positivity
theorem D_le {x y X Y : ℝ} (hx : 0≤x) (hy : 0≤y) (hX : x≤X) (hY : y≤Y) : D x y ≤ D X Y :=
  add_le_add (add_le_add (pow_le_pow_left₀ hx hX _) (mul_le_mul hX hY hy (hx.trans hX))) (pow_le_pow_left₀ hy hY _)

theorem cell_bound (s l z h : ℝ) (hs : 0 ≤ s) (hl : 0≤l) (lz : l≤z) (zh : z≤h) (hh : h≤1) :
    directLower s l h ≤ raw s z ∧ (0≤factorTerm s l → factorLower s l h ≤ factor s z) := by
  have cz : C l≤C z := U_le 2 hl lz (zh.trans hh)
  have ch : C z≤C h := U_le 2 (hl.trans lz) zh hh
  have lm := C_mem (show l ∈ Icc (0:ℝ) 1 from ⟨hl,lz.trans (zh.trans hh)⟩)
  have hm := C_mem (show h ∈ Icc (0:ℝ) 1 from ⟨hl.trans (lz.trans zh),hh⟩)
  have zm := C_mem (show z ∈ Icc (0:ℝ) 1 from ⟨hl.trans lz,zh.trans hh⟩)
  have ccz : C (C l) ≤ C (C z) := U_le 2 lm.1 cz zm.2
  have cch : C (C z) ≤ C (C h) := U_le 2 zm.1 ch hm.2
  have d₁ := D_le hl lm.1 lz cz
  have d₂ := D_le (hl.trans lz) zm.1 zh ch
  have zp := pow_le_pow_left₀ hl lz 3
  have zp' := pow_le_pow_left₀ (hl.trans lz) zh 3
  have cp := pow_le_pow_left₀ zm.1 ch 3
  have ccp := pow_le_pow_left₀ (C_mem lm).1 ccz 3
  constructor
  · unfold directLower raw
    have p : (C (C l))^3-2*(C h)^3+l^3 ≤ (C (C z))^3-2*(C z)^3+z^3 := by linarith only [zp,cp,ccp]
    linarith only [mul_le_mul_of_nonneg_left p hs,cch,cz,zh]
  · intro ft
    have ha := sub_nonneg.mpr (pow_le_one₀ (n:=3) hm.1 hm.2)
    have hb := sub_nonneg.mpr (pow_le_one₀ (n:=3) (hl.trans (lz.trans zh)) hh)
    have d₃ := D_le ha hb (sub_le_sub_left cp 1) (sub_le_sub_left zp' 1)
    have kl : D l (C l)*D (1-(C h)^3) (1-h^3) ≤ K z :=
      mul_le_mul d₁ d₃ (D_nn ha hb) (D_nn (hl.trans lz) zm.1)
    have kn : 0 ≤ K z := (mul_nonneg (D_nn hl lm.1) (D_nn ha hb)).trans kl
    have e := D_le lm.1 (C_mem lm).1 cz ccz
    have term : factorTerm s l ≤ s*D (C z) (C (C z))-1 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left e hs) 1
    unfold factorLower factor
    linarith only [mul_le_mul kl term ft kn,mul_le_mul_of_nonneg_left d₂ hs]

end MinimaxTernary

namespace MinimaxTernary
open Set
def test (fact : Bool) (s g l h : ℚ) : Bool :=
  if fact then decide (0≤factorTerm s l ∧ g≤factorLower s l h) else decide (g≤directLower s l h)

def check (fact : Bool) (s g : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,h => test fact s g l h
  | n+1,l,h => test fact s g l h ||
    (check fact s g n l ((l+h)/2) && check fact s g n ((l+h)/2) h)

theorem test_sound (fact : Bool) (s g l h : ℚ) (z : ℝ) (hs : 0 ≤ s) (hl : 0≤l)
    (lz : (l:ℝ)≤z) (zh : z≤(h:ℝ)) (hh : h≤1) (pass : test fact s g l h=true) :
    (g:ℝ) ≤ if fact then factor (s:ℝ) z else raw (s:ℝ) z := by
  have b := cell_bound s l z h (by exact_mod_cast hs) (by exact_mod_cast hl) lz zh (by exact_mod_cast hh)
  cases fact with
  | false =>
    simp only [test,Bool.false_eq_true,if_false,decide_eq_true_eq] at pass ⊢
    apply le_trans _ b.1
    unfold directLower C at pass ⊢
    exact_mod_cast pass
  | true =>
    simp only [test,if_true,decide_eq_true_eq] at pass ⊢
    have ⟨nn,fl⟩ := pass
    have nn' : 0≤factorTerm (s:ℝ) (l:ℝ) := by
      unfold factorTerm D C at nn ⊢
      exact_mod_cast nn
    apply le_trans _ (b.2 nn')
    unfold factorLower factorTerm D C at fl ⊢
    exact_mod_cast fl

theorem check_sound (fact : Bool) (s g : ℚ) (n : ℕ) (l h : ℚ) (z : ℝ)
    (hs : 0 ≤ s) (hl : 0≤l) (lz : (l:ℝ)≤z) (zh : z≤(h:ℝ)) (hh : h≤1) (pass : check fact s g n l h=true) :
    (g:ℝ) ≤ if fact then factor (s:ℝ) z else raw (s:ℝ) z := by
  induction n generalizing l h with
  | zero => exact test_sound fact s g l h z hs hl lz zh hh pass
  | succ n ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at pass
    rcases pass with ok|⟨lo,hi⟩
    · exact test_sound fact s g l h z hs hl lz zh hh ok
    · have lh : l≤h := by exact_mod_cast lz.trans zh
      by_cases mid : z ≤ (((l+h)/2:ℚ):ℝ)
      · exact ih l _ hl lz mid (by linarith) lo
      · exact ih _ h (by linarith) (le_of_lt (lt_of_not_ge mid)) zh hh hi

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem certificates : ∀ s ∈ [3*(17/25:ℚ)^2,3],
    check true s 0 10 (17/25) (41/50)=true ∧
    check false s (7/200) 10 (143/200) (4/5)=true ∧
    check false s (-(43/100)) 10 (41/50) 1=true := by
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> decide +kernel

end MinimaxTernary

namespace MinimaxTernary
open Set MinimaxArity

theorem left_factor {r z : ℝ} (hr : r^3=1-r) (h0 : 17/25≤r) (hz : r≤z) (h1 : z≤1) :
    0≤C z-z := by
  have hpos : 0≤r := by linarith
  have zp := hpos.trans hz
  have p := pow_le_pow_left₀ hpos hz 3
  have q := pow_le_one₀ (n:=3) zp h1
  have q' := pow_le_one₀ (n:=4) zp h1
  have hnon := mul_nonneg (mul_nonneg (mul_nonneg zp (sub_nonneg.mpr h1))
    (show 0≤z^3+z-1 by linarith only [hr,hz,p])) (show 0≤1+2*z-z^4-z^3 by linarith only [q,q',h0,hz])
  unfold C
  linarith only [hnon]

theorem extend (s g z : ℝ) (lo : 3*(17/25:ℝ)^2 ≤ s) (hi : s≤3)
    (p : g ≤ raw (3*(17/25:ℝ)^2) z) (q : g ≤ raw 3 z) : g≤raw s z := by
  unfold raw at *
  by_cases sign : 0 ≤ (C (C z))^3-2*(C z)^3+z^3
  · linarith only [p,mul_le_mul_of_nonneg_right lo sign]
  · linarith only [q,mul_le_mul_of_nonpos_right hi (le_of_not_ge sign)]

theorem ternary_bands : HasBands 2 := by
  let f := fun z : ℝ => z^3+z
  obtain ⟨r,hrb,hrv⟩ := intermediate_value_Icc (show (17/25:ℝ)≤143/200 by norm_num)
    (show ContinuousOn f _ from (show Continuous f by dsimp [f];fun_prop).continuousOn)
    (show (1:ℝ) ∈ Icc (f (17/25)) (f (143/200)) by constructor <;> norm_num [f])
  have hr : r^3=1-r := by change r^3+r=1 at hrv;linarith
  have hr₀ : 0<r := by linarith [hrb.1]
  refine ⟨r,143/200,4/5,41/50,7/200,43/100,hr₀,hr,hrb.2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : 0≤raw (s:ℝ) z := by
      have f := check_sound true s 0 10 (17/25) (41/50) z hs₀ (by norm_num)
        (by push_cast;linarith [hrb.1,hz.1]) (by push_cast;linarith [hz.2]) (by norm_num) (certificates s hs).1
      rw [raw_factor]
      exact mul_nonneg (left_factor hr hrb.1 hz.1 (by linarith [hz.2])) (by simpa using f)
    change 0 ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : (7/200:ℝ)≤raw (s:ℝ) z := by
      have f := check_sound false s (7/200) 10 (143/200) (4/5) z hs₀ (by norm_num)
        (by push_cast;exact hz.1) (by push_cast;exact hz.2) (by norm_num) (certificates s hs).2.1
      simpa using f
    change 7/200 ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : -(43/100:ℝ)≤raw (s:ℝ) z := by
      have f := check_sound false s (-(43/100)) 10 (41/50) 1 z hs₀ (by norm_num)
        (by push_cast;exact hz.1) (by push_cast;exact hz.2) (by norm_num) (certificates s hs).2.2
      simpa using f
    change -(43/100) ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · norm_num [B,Function.iterate_succ_apply',U]

end MinimaxTernary

theorem OMA.solution : OMA.R_mo_89219_R1.H3 := by
  intro k n hk hn condition
  rcases condition with small|bands
  · interval_cases k
    · exact MinimaxBinary.binary_gap n hn
    · linarith only [MinimaxArity.bands_gap 2 n hn MinimaxTernary.ternary_bands]
  · linarith only [MinimaxArity.bands_gap k n hn bands]
