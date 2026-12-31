import ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Atlas
import ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Main
import ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Units
import ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Modules

noncomputable section
namespace ArtinSoluble.R.Slice.LagrangianModules
open Bundle Setting Layer Charts Layers

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] (C : X.LagrangianModules)

def safeModules (t : Bool) : SafeModules D (X.O (⊥ : D.Pt X.toSliceRing)) where
  mod := C.𝓛 t
  stable hL hQ g _ hv := C.act_mem hL hQ g hv
  pull h hL hQ _ hv := C.pull_mem hL hQ h hv

def family : Option Bool → Bundle.Family (X.O (⊥ : D.Pt X.toSliceRing)) D.Probe (Layer.sub (D := D))
  | some t => (C.safeModules t).family
  | none => (C.safeModules false).family.sum (C.safeModules true).family

def W (o : Option Bool) : Bundle (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) D.Probe D.GK := (C.family o).bundle _

theorem W_le (t : Bool) : C.W (some t) ≤ C.W none := by
  cases t
  · exact Family.bundle_mono fun _ _ => le_sup_left
  · exact Family.bundle_mono fun _ _ => le_sup_right

structure Charted (B : D.Layer) (Q : Finset D.Probe) (y : D.Pt X.toSliceRing) : Prop where
  isAnticyclotomic : B.IsAnticyclotomic₂
  safeAt : X.SafeAt B Q y
  unit : ∀ t, ∃ J, C.Unit t B Q y J
  rank : ∃ (n : ℕ) (a : Fin n → B.Places Q ⊕ B.Places Q) (x : Bool → Fin n → B.Places Q ⊕ B.Places Q → X.O y),
    Fintype.card (B.Places Q) + B.r ≤ n ∧ (∀ t j, (X.reduction D.Γ).spec bot_le ∘ x t j ∈ C.𝓛 t B Q) ∧
    ∀ j k, x false j (a k) + x true j (a k) = if j = k then 1 else 0

variable {L B : D.Layer} {Q Q' : Finset D.Probe} {y : D.Pt X.toSliceRing} {t : Bool}

def _root_.ArtinSoluble.R.Slice.SafeAt.site (h : X.SafeAt B Q y) : Site D (X.reduction D.Γ) where
  Al := Cube.harmlessSet y
  Al₀ := Cube.harmlessSet (⊥ : D.Pt X.toSliceRing)
  simple := D.Simple y
  allowed := Cube.allowed h.inU
  allowed₀ := Cube.allowed (SafeAt.bot (X := X) h.safe h.splits).inU
  all a b := Cube.mem_layers_bot.2 ⟨a, b⟩
  dvd := by simpa using map_dvd (algebraMap X.Λ (Iwasawa X.Λ D.Γ)) X.u_dvd_p

theorem chartAt_of_unit (h : X.SafeAt B Q y) {J} (hJ : C.Unit t B Q y J) (hQ : Q ⊆ Q')
    (hq : ∀ q ∈ Q', D.Simple y q) (hl : L ∈ Cube.layers B Q' (Cube.harmlessSet y)) (hL : L.Safe) :
    (C.safeModules t).family.ChartAt ((X.reduction D.Γ).spec (bot_le : ⊥ ≤ y)).toRingHom L Q Q' (coords J) ∧
      ∃ J', C.Unit t L Q' y J' := by
  obtain ⟨I, hI⟩ : ∃ I : Finset (L.Places Q), ∀ z, z ∈ I ↔ (z.1, Layer.res hl.1 z.2) ∈ J :=
    ⟨Finset.univ.filter fun z : L.Places Q => (z.1, Layer.res hl.1 z.2) ∈ J, by simp⟩
  have l0 := mem_layers_subset hl hQ
  have u1 := C.unit_up h l0 hL hI hJ
  have s' : X.SafeAt L Q' y := ⟨hL, hl.2.1, h.inU, hq⟩
  have u2 : C.Unit t L Q' y (I.map (L.placesEmb hQ)) := C.unit_map s' hQ u1
  have u3 : C.Unit t L Q ⊥ I := C.unit_bot ⟨hL, l0.2.1, h.inU, h.simple⟩ u1
  obtain ⟨A, hA⟩ := C.exists_chart s' u2
  exact ⟨chartAt (C.safeModules t) _ J hl.1 hQ hL hl.2.1 hI A hA (C.𝓛_shrink hL hl.2.1 hQ u3 hA), _, u2⟩

theorem chartAt_bot (h : X.SafeAt B Q y) {J} (hJ : C.Unit t B Q y J) (hQ : Q ⊆ Q') (hle : L ≤ B)
    (hs : L.Splits Q') (hL : L.Safe) :
    (C.safeModules t).family.ChartAt (.id _) L Q Q' (coords J) ∧ ∃ J', C.Unit t L Q' ⊥ J' := by
  have u : C.Unit t B Q ⊥ J := C.unit_bot h hJ
  have e : ((X.reduction D.Γ).spec (bot_le : ⊥ ≤ (⊥ : D.Pt X.toSliceRing))).toRingHom = .id _ :=
    RingHom.ext fun _ => Reduction.spec_self _ _
  rw [← e]
  exact C.chartAt_of_unit (.bot h.safe h.splits) u hQ (SafeAt.bot (X := X) hL hs).simple
    (Cube.mem_layers_bot.2 ⟨hle, hs⟩) hL

theorem atlas (hB : B.IsAnticyclotomic₂) (h : X.SafeAt B Q y) {J} (hJ : C.Unit t B Q y J) :
    Atlas y B Q h.site (C.safeModules t).family (coords J) :=
  ⟨hB, shape_coords J, SafeModules.family_mono _, SafeModules.family_eq_bot _,
    fun a b c d => (C.chartAt_bot h hJ a b c d).1, fun a b c d => (C.chartAt_of_unit h hJ a b c d).1⟩

namespace Charted

variable {C} (h : C.Charted B Q y)
include h

theorem atlas_none : (∃ Z, Atlas y B Q h.safeAt.site (C.family none) Z) ∧
    letI f := ((X.reduction D.Γ).spec (bot_le : ⊥ ≤ y)).toRingHom
    (C.family none).intg f B Q ≤ (C.family (some false)).intg f B Q ⊔ (C.family (some true)).intg f B Q := by
  choose J hJ using h.unit
  obtain ⟨n, a, x, hn, x1, x2⟩ := h.rank
  set f := ((X.reduction D.Γ).spec (bot_le : ⊥ ≤ y)).toRingHom
  have hx : ∀ t j, B.ofFin Q (x t j) ∈ (C.family (some t)).intg f B Q := fun t j =>
    (C.safeModules t).push_ofFin_mem f h.safeAt.safe h.safeAt.splits (x1 t j)
  have hxa : ∀ j k, (B.ofFin Q (x false j) + B.ofFin Q (x true j)) (B.coordOf Q (a k)).1 (B.coordOf Q (a k)).2 =
      if j = k then 1 else 0 := fun j k => by
    change B.toFin Q (B.ofFin Q (x false j)) (a k) + B.toFin Q (B.ofFin Q (x true j)) (a k) = _
    rw [toFin_ofFin, toFin_ofFin, x2]
  have H := (C.atlas h.isAnticyclotomic h.safeAt (hJ false)).sum (C.atlas h.isAnticyclotomic h.safeAt (hJ true))
    (hn.trans (Fintype.card_fin n).ge) (fun k => B.coordOf Q (a k)) _ _ (hx false) (hx true) hxa
    fun {L Q'} hQ hle hs hL => (rank_le _ _).trans (by
      obtain ⟨I, hI⟩ := (C.chartAt_bot h.safeAt (hJ false) hQ hle hs hL).2
      obtain ⟨I', hI'⟩ := (C.chartAt_bot h.safeAt (hJ true) hQ hle hs hL).2
      rw [← Module.finrank_eq_rank, Nat.cast_le]
      exact C.finrank_le hL hs hI hI')
  refine ⟨⟨_, H⟩, fun v hv => ?_⟩
  have hf : Function.Injective f := Reduction.spec_injective _ _
  obtain ⟨w, w1, w2⟩ : ∃ w ∈ (C.family (some false)).intg f B Q ⊔ (C.family (some true)).intg f B Q,
      ∀ k, B.toFin Q w (a k) = B.toFin Q v (a k) :=
    ⟨∑ j, B.toFin Q v (a j) • (B.ofFin Q (x false j) + B.ofFin Q (x true j)),
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.add_mem_sup (hx _ j) (hx _ j)), fun k => by
        simp only [toFin, Finset.sum_apply, Pi.smul_apply, hxa]; simp⟩
  have w3 : w ∈ (C.family none).intg f B Q := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 w1
    exact add_mem (Submodule.mem_sup_left (S := (C.family (some false)).mod B Q) ha)
      (Submodule.mem_sup_right (T := (C.family (some true)).mod B Q) hb)
  have fv := Family.isFn_of_mem_intg hf hv
  have fw := Family.isFn_of_mem_intg hf w3
  have e := (H.chart₀ subset_rfl le_rfl h.safeAt.splits h.safeAt.safe).ext w3 hv (by
    rintro i g (⟨k, rfl, e⟩ | ⟨q, hq, rfl⟩) <;> refine congrArg f ?_
    · exact (fw.congr_gal _ e.symm).trans ((w2 k).trans (fv.congr_gal _ e))
    · rw [fv.supp _ (by simpa), fw.supp _ (by simpa)])
  obtain rfl : w = v := funext₂ fun i g => hf (congrFun₂ e i g)
  exact w1

theorem atlas : ∀ o, ∃ Z, Atlas y B Q h.safeAt.site (C.family o) Z
  | some t => (h.unit t).elim fun _ hJ => ⟨_, C.atlas h.isAnticyclotomic h.safeAt hJ⟩
  | none => h.atlas_none.1

theorem splitOn (o) (hL : L ∈ Cube.layers B Q (Cube.harmlessSet y)) :
    (C.W o).SplitOn B.sub L.sub Q (y.asIdeal.comap (X.reduction D.Γ).π).primeCompl :=
  (h.atlas o).elim fun _ a => a.splitOn h.safeAt.simple hL

theorem enlargeOn (o) (hQ : Q ⊆ Q') (hq : ∀ q ∈ Q', D.Simple y q) (hL : L ∈ Cube.layers B Q' (Cube.harmlessSet y)) :
    (C.W o).EnlargeOn L.sub Q Q' (y.asIdeal.comap (X.reduction D.Γ).π).primeCompl :=
  (h.atlas o).elim fun _ a => a.enlargeOn hQ hq hL

variable {S : Type} [CommRing S] [Algebra (Iwasawa X.Λ D.Γ) S] (φ : X.O y →+* S)
  (hφ : ∀ a, φ (algebraMap (Iwasawa X.Λ D.Γ) _ a) = algebraMap _ S a) {m : ℕ}
  (hu : algebraMap _ S (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) ^ m = 0)
include hφ hu

end Charted
end ArtinSoluble.R.Slice.LagrangianModules
