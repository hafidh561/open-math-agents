import OMAReductions.R_wp_bipartite_graph_R1


/-
Adapted from the uniform-word certificate of Matthew J. Colbrook and Catherine
Drysdale, Crown graphs maximise the representation number of bipartite graphs,
at miinadietrich/crown_graphs_maximise revision
f7496aebabdac7ec8c64ce8f0e14072e8038bd5a, Apache License 2.0.
This adaptation selects the graph and word transport lemmas, scopes the finite
checks to each theorem, and relates the resulting words to the registered H1.
Crown graph representation bounds
Copyright 2026 Matthew J. Colbrook and Catherine Drysdale.

The certificate replay helpers in lean/generated/CertificateReplay.lean,
CertificateReplaySix.lean, CertificateReplayDirectKernel.lean and
CertificateOriginalCache.lean adapt Mathlib/Tactic/Sat/FromLRAT.lean
by Mario Carneiro, distributed under the Apache License, Version 2.0.

The proof development uses Lean, its standard library, mathlib and the
dependencies identified in lean/lake-manifest.json. These dependencies retain
their respective copyright notices and licences. External checking tools
and their licences are listed in tools/pins.json and docs/dependencies.md.

The paired word construction follows the construction of Mozhui and Krishna,
as developed in the accompanying paper by Colbrook and Drysdale. Mathematical
sources and the formal theorem map are listed in docs/mathematics.md.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- Source module Crown.Definitions -/
namespace Crown


def restrictPair {V : Type*} [DecidableEq V] (w : List V) (a b : V) : List V :=
  w.filter fun x => x = a ∨ x = b


def Alternates {V : Type*} [DecidableEq V] (w : List V) (a b : V) : Prop :=
  (restrictPair w a b).IsChain (· ≠ ·)


def Uniform {V : Type*} [DecidableEq V] (k : ℕ) (w : List V) : Prop :=
  ∀ v, w.count v = k


def Represents {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (w : List V) : Prop :=
  0 < k ∧ Uniform k w ∧ ∀ a b, a ≠ b → (G.Adj a b ↔ Alternates w a b)


def KRepresentable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w, Represents G k w


end Crown

/- Source module Crown.Words -/
namespace Crown
variable {V : Type*} [DecidableEq V]

theorem restrictPair_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (w : List V) (a b : V) :
    restrictPair (w.map f) (f a) (f b) = (restrictPair w a b).map f := by
  unfold restrictPair
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : x = a ∨ x = b <;> simp [hf.eq_iff, hx] <;>
      simpa only [Bool.decide_or] using ih

theorem alternates_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (w : List V) (a b : V) :
    Alternates (w.map f) (f a) (f b) ↔ Alternates w a b := by
  simp only [Alternates, restrictPair_map f hf, List.isChain_map, hf.ne_iff]


theorem represents_equiv {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b)
    {k : ℕ} {w : List V} (h : Represents G k w) :
    Represents H k (w.map e) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    simpa only [List.count_map_of_injective w e e.injective] using h.2.1 u
  · intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [he, alternates_map e e.injective]
    exact h.2.2 a b (fun hh => hab (congrArg e hh))



def restrictVertices (p : V → Prop) [DecidablePred p] (w : List V) : List {v // p v} :=
  w.filterMap fun v => if h : p v then some ⟨v, h⟩ else none

omit [DecidableEq V] in
theorem map_restrictVertices (p : V → Prop) [DecidablePred p] (w : List V) :
    (restrictVertices p w).map Subtype.val = w.filter (fun v => decide (p v)) := by
  unfold restrictVertices
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : p x <;> simpa [hx] using ih

theorem restrictPair_filter (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : V) (ha : p a) (hb : p b) :
    restrictPair (w.filter fun v => decide (p v)) a b = restrictPair w a b := by
  unfold restrictPair
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases hx : x = a ∨ x = b
  · have hp : p x := hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    simp [hx, hp]
  · simp [hx]

theorem alternates_restrictVertices (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : {v // p v}) :
    Alternates (restrictVertices p w) a b ↔ Alternates w a.val b.val := by
  rw [← alternates_map Subtype.val Subtype.val_injective, map_restrictVertices]
  simp only [Alternates, restrictPair_filter p w a.val b.val a.property b.property]

theorem count_restrictVertices (p : V → Prop) [DecidablePred p]
    (w : List V) (a : {v // p v}) : (restrictVertices p w).count a = w.count a.val := by
  rw [← List.count_map_of_injective (restrictVertices p w) Subtype.val
    Subtype.val_injective, map_restrictVertices]
  exact List.count_filter (by simp [a.property])


theorem represents_induce {G : SimpleGraph V} {k : ℕ} {w : List V}
    (h : Represents G k w) (p : V → Prop) [DecidablePred p] :
    Represents (G.induce {v | p v}) k (restrictVertices p w) := by
  refine ⟨h.1, fun a => ?_, fun a b hab => ?_⟩
  · have ha := (count_restrictVertices p w a).trans (h.2.1 a.val)
    have hcount : @List.count _ instBEqOfDecidableEq a (restrictVertices p w) =
        @List.count _ Subtype.instBEq a (restrictVertices p w) := by
      apply List.countP_congr
      intro x _
      simp only [beq_iff_eq]
    exact hcount.trans ha
  · rw [alternates_restrictVertices]
    exact h.2.2 a.val b.val (fun he => hab (Subtype.ext he))

theorem kRepresentable_induce {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) (p : V → Prop) [DecidablePred p] :
    KRepresentable (G.induce {v | p v}) k := by
  obtain ⟨w, hw⟩ := h
  exact ⟨restrictVertices p w, represents_induce hw p⟩



theorem kRepresentable_of_inducedEmbedding {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (he : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) {k : ℕ}
    (h : KRepresentable H k) : KRepresentable G k := by
  classical
  obtain ⟨w, hw⟩ := kRepresentable_induce h (fun v => v ∈ Set.range f)
  let e : V ≃ Set.range f := Equiv.ofInjective f f.injective
  refine ⟨w.map e.symm, represents_equiv e.symm ?_ hw⟩
  intro a b
  have ha : f (e.symm a) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  have hb : f (e.symm b) = b.val := congrArg Subtype.val (e.apply_symm_apply b)
  simpa only [SimpleGraph.induce_adj, ha, hb] using he (e.symm a) (e.symm b)



end Crown

/- Source module Crown.SmallBipartiteData -/
namespace Crown.SmallBipartite

def unpack (x : ℕ) : List (Fin 6) :=
  (List.range 12).map fun i => Fin.ofNat 6 ((x >>> (3 * i)) &&& 7)

def words0 : Array ℕ := #[
  1402390152,
]

def words1 : Array ℕ := #[
  1402390152, 21023984410, 12436179737, 30756901219, 11364567825, 22169096546, 13595943265, 39902618156,
  11232479953, 21097484634, 12524331353, 31314813483, 11467370833, 22741660202, 14285943849, 44350714949,
  11217832145, 20965396762, 12392243481, 30243201571, 11335282961, 21670048290, 13214331937, 35762910276,
  11217846481, 20613087770, 12157371417, 27189756995, 11217847825, 18734040642, 11217847937, 11217847944,
]

def words2 : Array ℕ := #[
  1402390152, 12436179737, 11364567825, 13595943265, 11232479953, 12524331353, 11467370833, 14285943849,
  11217832145, 12392243481, 11335282961, 13214331937, 11217846481, 12157371417, 11217847825, 11217847937,
  3846511384, 30738515299, 40135628332, 40020058220, 31679911979, 31432253547, 45290238093, 45290238989,
  30740388387, 30360641635, 36702433420, 36702434316, 28129280139, 28129281035, 18734040593, 18734040705,
  2774899472, 40003540012, 22148843362, 40152150124, 23092107306, 46347198669, 22976540778, 46347200013,
  22152583714, 37759393996, 21904928866, 37759395340, 20613087434, 27189756953, 20613088778, 27189757121,
  5006271328, 40003543596, 40135635500, 40047583788, 47284855557, 47519736581, 47651828485, 45525120013,
  39768662852, 40003543876, 40135635780, 36937315340, 39768662880, 28129281049, 20613088785, 20613088897,
  2642811600, 31415735339, 22960018986, 47418810637, 21075364186, 31696437355, 23108632682, 47418812429,
  21080971802, 30243201291, 21670048010, 35762910241, 20965408858, 30243203083, 21670049802, 35762910465,
  3934659416, 31415738923, 46213243589, 46448124613, 31679922731, 31474459179, 46712308421, 45657211917,
  31180858179, 31415739203, 31180858200, 36702434337, 31679923011, 28481602571, 21670049809, 21670049921,
  2877698896, 45156283013, 22960026154, 45508604549, 23092118058, 45640696453, 23018746410, 46728824333,
  22607704898, 22607704912, 22960026434, 37759395361, 23092118338, 30243203097, 20965410314, 30243203265,
  5696271464, 45156283461, 46213244485, 45508604997, 47284856901, 45640696901, 46712309317, 45567325253,
  43277235304, 45156283496, 46213244520, 45508605032, 47284856936, 45640696936, 46712309352, 20965410433,
  2628163792, 30344123427, 21888407074, 39902617932, 20948883482, 31314813259, 22741659978, 44350714921,
  20941409050, 30756917347, 22169112674, 39902620172, 21097500762, 31314815499, 22741662218, 44350715201,
  3802571544, 30344127011, 37625438916, 37860319940, 30109246211, 30344127235, 30109246232, 45290239017,
  30740402723, 30417527331, 38256595652, 37201499148, 30740402947, 28613694475, 22741662225, 22741662337,
  2745611024, 36568478340, 21888414242, 36920799876, 21536092930, 21536092944, 21888414466, 46347200041,
  22152598050, 37184983684, 21961814562, 38273111564, 22152598274, 31314815513, 21097502218, 31314815681,
  4624659552, 36568478788, 37625439812, 36920800324, 34689430624, 36568478816, 37625439840, 36920800352,
  39768664644, 37184984132, 38256596548, 36994200644, 39768664672, 37184984160, 38256596576, 21097502337,
  2628174544, 27995325059, 20479132354, 20479132368, 20948894234, 28465087107, 20948894402, 47418812457,
  21080986138, 28597179011, 21080986306, 39902620193, 21022294554, 30756919307, 22169114634, 39902620417,
  3567699032, 27995325507, 26116277336, 27995325528, 30109247555, 28465087555, 30109247576, 28465087576,
  31180859971, 28597179459, 31180859992, 28597179480, 30740404291, 28538487875, 30740404312, 22169114753,
  2628175440, 17660560976, 20479133250, 20479133264, 21536094274, 21536094288, 20948895298, 20948895312,
  22607706690, 22607706704, 21080987202, 21080987216, 22152599618, 22152599632, 21022295618, 30756919489,
  2628175496, 17660561032, 26116277448, 20479133320, 34689430792, 21536094344, 30109247688, 20948895368,
  43277235528, 22607706760, 31180860104, 21080987272, 39768664840, 22152599688, 30740404424, 21022295688,
]

def words3 : Array ℕ := #[
  1402390152, 11364567825, 11232479953, 11467370833, 11217832145, 11335282961, 11217846481, 11217847825,
  2774899472, 22148843362, 23092107306, 22976540778, 22152583714, 21904928866, 20613087434, 20613088778,
  2642811600, 22960018986, 21075364186, 23108632682, 21080971802, 21670048010, 20965408858, 21670049802,
  2877698896, 22960026154, 23092118058, 23018746410, 22607704898, 22960026434, 23092118338, 20965410314,
  2628163792, 21888407074, 20948883482, 22741659978, 20941409050, 22169112674, 21097500762, 22741662218,
  2745611024, 21888414242, 21536092930, 21888414466, 22152598050, 21961814562, 22152598274, 21097502218,
  2628174544, 20479132354, 20948894234, 20948894402, 21080986138, 21080986306, 21022294554, 22169114634,
  2628175440, 20479133250, 21536094274, 20948895298, 22607706690, 21080987202, 22152599618, 21022295618,
  1701423880, 13561038689, 14502438953, 14403383465, 13562915361, 13331771553, 12157370577, 12157371921,
  4987885408, 39750275308, 47266469637, 43508371685, 39750276932, 35052654828, 39750276960, 27189757457,
  5929281640, 47383906061, 46442514645, 44095571557, 43510245480, 35880349857, 28481601626, 9215739724,
  5813711528, 44565332709, 43156051493, 43156050149, 43394675368, 46213247656, 28481601738, 28481603082,
  4989758048, 39867713356, 35054529120, 44468154537, 37852842708, 35522414188, 28613693530, 9333180173,
  4742099616, 36109615852, 34806870688, 37625442976, 34582894124, 34582892780, 28613693642, 28613694986,
  3567698640, 39867713377, 28465087002, 28465087170, 28597178906, 28597179074, 28538487322, 28538487490,
  3567699536, 26116277840, 1699551044, 28465088066, 1816991493, 28597179970, 28540321994, 28538488386,
  1569336008, 14370350633, 12487559513, 14535475369, 12491303449, 13214331153, 12392251545, 13214332945,
  5797193320, 47515993877, 46310426829, 44079056989, 43378157160, 36937314402, 27424637081, 9081784651,
  3914406232, 46192990405, 31160602923, 43374416157, 31160604995, 31160605016, 26462982443, 35762911249,
  5945803432, 43139536925, 44431377181, 43139535133, 43526767272, 36937314570, 47284863656, 36937316362,
  3918146136, 26466724440, 31278041419, 44600246441, 30336650003, 37201498210, 26932742251, 9316665549,
  4624659216, 36920799778, 31278041433, 36920800002, 37184983586, 36994200098, 37184983810, 36994200322,
  3802579608, 26351157912, 27519943467, 30109254296, 25993222187, 37201498378, 25993220395, 37201500170,
  4624660560, 1565595971, 34689431632, 36920801346, 1800476869, 36996034826, 37184985154, 36994201666,
  1804219720, 14370354217, 14502446121, 14429074473, 14018032961, 14370354497, 14502446401, 12392252945,
  5797196904, 45636945125, 43288143397, 43288142053, 43378160744, 46196733032, 27424637137, 27424638481,
  5929288808, 43271628829, 45502989597, 43271627037, 43510252648, 35880349969, 47268349032, 35880351761,
  5841237096, 44359754469, 44343239453, 43124855069, 43422200936, 5543893021, 5545727525, 5543891229,
  5562316104, 44435125289, 44567217193, 44493845545, 30336650010, 44435125569, 44567217473, 44493845825,
  5797197128, 46314173481, 34806870800, 13999605853, 43378160968, 21499251356, 47287441224, 46372894017,
  5929289032, 26351157968, 47385789481, 14001440357, 43510252872, 46211864904, 20427606691, 47429829953,
  3802580560, 26351158864, 34806872144, 13999604509, 43422201160, 46240773448, 47297709384, 30417536578,
  1554688200, 13298738721, 12359215129, 14285943121, 12353604377, 13595955361, 12524343449, 14285945361,
  4725581408, 39999801172, 34790352480, 45525119082, 37720754892, 35489385052, 27556728985, 9065270027,
  3786057816, 26334636120, 31410129235, 45657210986, 30204562187, 36144533665, 26916227683, 9182710476,
  5696271184, 45508604458, 45640696362, 45567324714, 30204562201, 45508604738, 45640696642, 45567324994,
  3780451096, 37603318468, 30087125763, 30087125784, 30087123299, 34784743772, 26329026915, 44350716433,
  5006283424, 34549864988, 35071054496, 45525119306, 35841704796, 34549862748, 39768674976, 45525121546,
  3934671512, 26483249816, 25976707619, 45657211210, 27385987939, 31180870296, 25976705379, 45657213450,
  5696272976, 1549081347, 1666521796, 45569159498, 43277236816, 45508606530, 45640698434, 45567326786,
  1672131848, 13298742305, 12946420993, 13298742529, 13562926113, 13372142625, 13562926337, 12524344849,
  4725584992, 37181228268, 34790356064, 37608928352, 34714986028, 34714984684, 27556729041, 27556730385,
  4490704136, 35847320609, 31410129242, 35847320833, 36111504417, 35920720929, 36111504641, 35920721153,
  4725585160, 37726368801, 34790356232, 22572730525, 43394675536, 12926126684, 39773345544, 37799769345,
  4989768800, 34681956892, 35054539872, 44468154705, 36913317212, 34681954652, 39752160352, 44468156945,
  4784305248, 35786597100, 34849076320, 4470413852, 35753567068, 34535182684, 4474082860, 4470411612,
  4989768968, 26483249872, 35054540040, 37622192904, 39869600801, 12929795692, 20429441195, 39913641217,
  3934672464, 26483250768, 34849076488, 37667648776, 43394677328, 12926124892, 39781520648, 31474472514,
  1554695368, 11889460417, 12359222297, 12359222465, 12491314201, 12491314369, 12432622617, 13595957265,
  3433743560, 39999801186, 27391607833, 27391608001, 27523699737, 27523699905, 27465008153, 27465008321,
  3786064984, 26334643288, 28591555883, 30092739672, 26125314091, 36144533777, 26125312299, 36144535569,
  3786065096, 26334643400, 30210180121, 22574565029, 43526767440, 31183673544, 11854482019, 30283580609,
  3918156888, 26466735192, 26108799523, 44600246609, 28457600355, 31164355672, 26108797283, 44600248849,
  3918157000, 26466735304, 35071054608, 30108097224, 31281796121, 21502920364, 11856316523, 31340516545,
  3844785240, 26393363544, 27196924715, 3398769187, 27180409699, 3400603691, 25947345251, 3398766947,
  5006284880, 26393363656, 35071055952, 30151460040, 43526769232, 31208395976, 11854480227, 40047597634,
  1554695816, 11889460865, 12946421889, 12359222913, 14018034305, 12491314817, 13562927233, 12432623233,
  3433744008, 25982322312, 2771167044, 27391608449, 2888607493, 27523700353, 27468677329, 27465008769,
  4490705032, 2637211971, 34555476104, 35847321729, 2872092869, 35924390161, 36111505537, 35920722049,
  3786065544, 26334643848, 34790357128, 22572729629, 43424035664, 46242607952, 47299543888, 30283581057,
  5562317448, 2620697347, 2738137796, 44497514833, 43143281288, 44435126913, 44567218817, 44493847169,
  3918157448, 26466735752, 34850910992, 37669483280, 43378162312, 21499250012, 39783355152, 31340516993,
  4989769864, 26395198160, 35054540936, 30153294544, 43510254216, 31210230480, 20427605347, 39913642113,
  3844785800, 26393364104, 34849077384, 30151460488, 43422202504, 31208396424, 39781521544, 30738663048,
]

def crossGraph {A B : Type*} (edge : A → B → Bool) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b => edge a b = true
    | .inr b, .inl a => edge a b = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> simp⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

instance {A B : Type*} (edge : A → B → Bool) : DecidableRel (crossGraph edge).Adj :=
  fun a b => by cases a <;> cases b <;> dsimp [crossGraph] <;> infer_instance

def edgeIndex (m : ℕ) (edge : Fin m → Fin (6-m) → Bool) : ℕ :=
  ∑ a : Fin m, ∑ b : Fin (6-m), if edge a b then 2 ^ (a.val * (6-m) + b.val) else 0

def decodeVertex (m : ℕ) (hm : m ≤ 6) (v : Fin 6) : Fin m ⊕ Fin (6-m) :=
  if h : v.val < m then .inl ⟨v.val, h⟩ else .inr ⟨v.val - m, by omega⟩

def candidate (m : ℕ) (hm : m ≤ 6) (table : Array ℕ)
    (edge : Fin m → Fin (6-m) → Bool) : List (Fin m ⊕ Fin (6-m)) :=
  (unpack (table.getD (edgeIndex m edge) 0)).map (decodeVertex m hm)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem all_zero_six : ∀ edge : Fin 0 → Fin 6 → Bool,
    Represents (crossGraph edge) 2 (candidate 0 (by decide) words0 edge) := by
  unfold Represents Uniform Alternates restrictPair
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem all_one_five : ∀ edge : Fin 1 → Fin 5 → Bool,
    Represents (crossGraph edge) 2 (candidate 1 (by decide) words1 edge) := by
  unfold Represents Uniform Alternates restrictPair
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem all_two_four : ∀ edge : Fin 2 → Fin 4 → Bool,
    Represents (crossGraph edge) 2 (candidate 2 (by decide) words2 edge) := by
  unfold Represents Uniform Alternates restrictPair
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem all_three_three : ∀ edge : Fin 3 → Fin 3 → Bool,
    Represents (crossGraph edge) 2 (candidate 3 (by decide) words3 edge) := by
  unfold Represents Uniform Alternates restrictPair
  decide


end Crown.SmallBipartite

/- Source module Crown.SmallGraph -/
namespace Crown

open SmallBipartite

theorem six_cross_two_uniform (m : ℕ) (hm : m ≤ 3)
    (edge : Fin m → Fin (6-m) → Bool) : KRepresentable (crossGraph edge) 2 := by
  interval_cases m
  · exact ⟨_, all_zero_six edge⟩
  · exact ⟨_, all_one_five edge⟩
  · exact ⟨_, all_two_four edge⟩
  · exact ⟨_, all_three_three edge⟩

theorem small_cross_ordered {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (edge : A → B → Bool)
    (hA : Fintype.card A ≤ 3) (hN : Fintype.card A + Fintype.card B ≤ 6) :
    KRepresentable (crossGraph edge) 2 := by
  classical
  let m := Fintype.card A
  let n := Fintype.card B
  let eA : A ≃ Fin m := Fintype.equivFin A
  let eB : B ≃ Fin n := Fintype.equivFin B
  have hn : n ≤ 6-m := by dsimp [m,n]; omega
  let fB : B ↪ Fin (6-m) :=
    ⟨fun b => ⟨(eB b).val, Nat.lt_of_lt_of_le (eB b).isLt hn⟩,
      fun _ _ h => eB.injective (Fin.ext (congrArg (fun x : Fin (6-m) => x.val) h))⟩
  let f : A ⊕ B ↪ Fin m ⊕ Fin (6-m) := eA.toEmbedding.sumMap fB
  let expanded : Fin m → Fin (6-m) → Bool := fun a b =>
    if h : b.val < n then edge (eA.symm a) (eB.symm ⟨b.val,h⟩) else false
  have hexp (a : A) (b : B) : expanded (eA a) (fB b) = edge a b := by
    change (if h : (eB b).val < n then
      edge (eA.symm (eA a)) (eB.symm ⟨(eB b).val,h⟩) else false) = edge a b
    rw [dif_pos (eB b).isLt]
    simp
  apply kRepresentable_of_inducedEmbedding f ?_ (six_cross_two_uniform m hA expanded)
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b =>
      change edge a b = true ↔ expanded (eA a) (fB b) = true
      rw [hexp]
  | inr a =>
    cases b with
    | inl b =>
      change edge b a = true ↔ expanded (eA b) (fB a) = true
      rw [hexp]
    | inr b => rfl

theorem small_cross_two_uniform {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (edge : A → B → Bool)
    (hN : Fintype.card A + Fintype.card B ≤ 6) :
    KRepresentable (crossGraph edge) 2 := by
  by_cases hA : Fintype.card A ≤ 3
  · exact small_cross_ordered edge hA hN
  · have hB : Fintype.card B ≤ 3 := by omega
    obtain ⟨w, hw⟩ := small_cross_ordered (fun b a => edge a b) hB (by omega)
    refine ⟨w.map (Equiv.sumComm B A), represents_equiv (Equiv.sumComm B A) ?_ hw⟩
    intro a b
    cases a <;> cases b <;> rfl

theorem small_bipartite_two_uniform_proof {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) (hN : Fintype.card V ≤ 6) :
    KRepresentable G 2 := by
  classical
  obtain ⟨c, hc⟩ := hb
  let p : V → Prop := fun v => c v = 0
  let A := {v // p v}
  let B := {v // ¬p v}
  let e : A ⊕ B ≃ V := Equiv.sumCompl p
  let edge : A → B → Bool := fun a b => decide (G.Adj a.val b.val)
  have hcard : Fintype.card A + Fintype.card B ≤ 6 := by
    have he := Fintype.card_congr e
    simpa using he.le.trans hN
  obtain ⟨w, hw⟩ := small_cross_two_uniform edge hcard
  refine ⟨w.map e, represents_equiv e ?_ hw⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change G.Adj a.val b.val ↔ False
      refine ⟨fun h => ?_, False.elim⟩
      have hne := hc h
      have ha := a.property
      have hb := b.property
      change c a.val = 0 at ha
      change c b.val = 0 at hb
      exact hne (ha.trans hb.symm)
    | inr b =>
      change G.Adj a.val b.val ↔ decide (G.Adj a.val b.val) = true
      simp
  | inr a =>
    cases b with
    | inl b =>
      change G.Adj a.val b.val ↔ decide (G.Adj b.val a.val) = true
      simpa using G.adj_comm a.val b.val
    | inr b =>
      change G.Adj a.val b.val ↔ False
      refine ⟨fun h => ?_, False.elim⟩
      have hne := hc h
      have ha := a.property
      have hb := b.property
      change c a.val ≠ 0 at ha
      change c b.val ≠ 0 at hb
      change c a.val ≠ c b.val at hne
      omega


end Crown

theorem OMA.solution : OMA.R_wp_bipartite_graph_R1.H1 := by
  intro V instV instD G hcard hb
  obtain ⟨w, hw⟩ := Crown.small_bipartite_two_uniform_proof G hb hcard
  exact ⟨w, hw.2⟩
