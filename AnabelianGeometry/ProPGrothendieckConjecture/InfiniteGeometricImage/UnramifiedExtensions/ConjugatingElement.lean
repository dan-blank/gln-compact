import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.CentralCocycleGluing
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.FormValues

noncomputable section
namespace ProPGrothendieck.SO.W
open Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {p : ℕ} [hp : Fact p.Prime] {F E : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [Group E] [TopologicalSpace E] {α : E →* MulAut F} {u : E →* ℤ_[p]ˣ}
  (pr : SecondMomentDistributions.ProP p F) (c : Continuous fun z : E × F => α z.1 z.2) (cu : Continuous u)
include pr c cu
theorem sc_nr (a b : F) {O : Set F} (o : IsOpen O) (h : ∀ g, g⁻¹ * a * g = b → g ∈ O) : ∀ᶠ e in 𝓝 1, ∀ g, MarkedGraphOfGroups.IsPadicPower₄ p b (u e : ℤ_[p]ˣ) (g⁻¹ * α e a * g) → g ∈ O := by
  obtain ⟨-, ε, cε, e1, -⟩ := exists_padicPower pr b 1
  refine mem_of_superset ((isClosedMap_fst_of_compactSpace _ ((o.isClosed_compl.preimage continuous_snd).inter (isClosed_eq (f := fun z : E × F => z.2⁻¹ * α z.1 a * z.2) (g := fun z => ε (ofAdd (u z.1).1))
    ((continuous_snd.inv.mul (c.comp (continuous_fst.prodMk continuous_const))).mul continuous_snd) (cε.comp (continuous_ofAdd.comp (Units.continuous_val.comp (cu.comp continuous_fst))))))).isOpen_compl.mem_nhds ?_)
    fun e n g w => by_contra fun q => n ⟨(e, g), ⟨q, padicPower_unique w ⟨ε, cε, e1, rfl⟩⟩, rfl⟩
  rintro ⟨⟨_, g⟩, ⟨q, w⟩, rfl⟩
  exact q (h g (by simpa [e1] using w))
theorem eventually_preserves_graph (p2 : p ≠ 2) {k n g} {G : CuspidalGraphOfGroups F k n} {x} (gd : G.Good p x g) (h : ∀ᶠ e in 𝓝 1, ∃ I : G.Iso G, Legs I ∧ G.NatBy p G (α e) (u e : ℤ_[p]ˣ) I) : ∀ᶠ e in 𝓝 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (α e) (u e) G := by
  have : MeasureValuedCocycles.Pf F := {}
  have iv : ∀ y f : F, f⁻¹ * y * f = y⁻¹ → y = 1 := fun y f o => by
    have od : ∀ i, ∃ j, p ^ i = 2 * j + 1 := fun i => (hp.1.odd_of_ne_two p2).pow
    have o2 : Commute y (f ^ 2) := by
      have : y * f = f * y⁻¹ := by rw [← o]; group
      exact show _ = _ by rw [sq, ← mul_assoc, this, mul_assoc, mul_assoc, mul_right_inj, inv_mul_eq_iff_eq_mul, ← mul_assoc, this, inv_mul_cancel_right]
    have t := ((M.tendsto_pow_prime_pow_one_of_proP pr f).inv.mul_const y).mul (M.tendsto_pow_prime_pow_one_of_proP pr f)
    have e : y = y⁻¹ := by
      simpa using tendsto_nhds_unique t (tendsto_const_nhds.congr fun i => (od i).elim fun j q => by rw [q, pow_succ, pow_mul, ← o, mul_inv_rev, mul_assoc f⁻¹ _ y, (o2.pow_right j).symm.inv_left.eq]; group)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun i => (od i).elim fun j q => by rw [q, pow_succ, pow_mul, sq, mul_eq_one_iff_eq_inv.2 e, one_pow, one_mul]) (M.tendsto_pow_prime_pow_one_of_proP pr y)
  have yc : ∀ e, G.y (.inl (e, false)) = (G.t e)⁻¹ * (G.c e)⁻¹ * G.t e := fun e => by rw [show G.c e = _ from eq_inv_of_mul_eq_one_right (gd.1.2.1 e)]; group
  have cc : ∀ b : Fin k × Bool, ConjCyc (G.c b.1) (G.y (.inl b)) := by
    rintro ⟨e, _ | _⟩
    · refine ⟨(G.t e)⁻¹, ?_⟩
      rw [yc, show (G.t e)⁻¹ * (G.c e)⁻¹ * G.t e = ((G.t e)⁻¹ * G.c e * (G.t e)⁻¹⁻¹)⁻¹ by group, Cyc, Subgroup.zpowers_inv]; rfl
    exact conjCyc_refl₂ _
  have ne : ∀ b b' : Fin k × Bool, ∀ f, f⁻¹ * G.y (.inl b) * f = G.y (.inl b') → b = b' := by
    rintro ⟨e, s⟩ ⟨e', s'⟩ f o
    obtain rfl : e = e' := by_contra fun q => gd.2.1.2 e e' q (conjCyc_trans (cc (e, s)) (conjCyc_trans ⟨f⁻¹, by rw [← o, inv_inv]⟩ (conjCyc_symm₂ (cc (e', s')))))
    refine by_contra fun q => (gd.2.1.1 e).1.1 ?_
    cases s <;> cases s' <;> first | exact (q rfl).elim | rw [yc] at o
    exacts [inv_eq_one.1 (iv _ (G.t e * f) (by rw [inv_inv]; exact .trans (by group) o)), iv _ (f * (G.t e)⁻¹) (.trans (by simp [CuspidalGraphOfGroups.c, mul_assoc]) ((congrArg (G.t e * · * (G.t e)⁻¹) o).trans (by group)))]
  filter_upwards [h, eventually_all.2 fun b => eventually_all.2 fun b' => sc_nr pr c cu (G.y (.inl b)) (G.y (.inl b')) (O := {_g | b = b'}) isOpen_const (ne b b')] with e ⟨I, l, nb⟩ w
  refine ⟨I, Equiv.ext ?_, nb⟩
  rintro (b | j)
  · obtain ⟨f, -, q⟩ := nb
    obtain ⟨d, -, q⟩ := q (.inl b)
    obtain ⟨b' | j, o⟩ : ∃ z, I.τ (.inl b) = z := ⟨_, rfl⟩
    · exact o.trans (congrArg _ (w b b' _ (o ▸ q)).symm)
    exact nomatch I.τ.injective (o.trans (l j).symm)
  exact l j
end
theorem continuous_multiplier {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {α : E →* MulAut Y.Q} {u : E →* ℤ_[p]ˣ} (c : Continuous fun z : E × Y.Q => α z.1 z.2) (h : ∀ e, HasMultiplier₂ (α e) (u e)) : Continuous u := by
  obtain ⟨f, g, cf, cg, o⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  have k : ∀ (f : Y.Q →* Multiplicative ℤ_[p]) y, Continuous f → Continuous fun e => (f (α e y)).toAdd := fun f y a => continuous_toAdd.comp (a.comp (c.comp (.prodMk_left y)))
  have cv : Continuous fun e => (u e).1 := (continuous_finsetSum Finset.univ fun i _ => ((k f (Y.a i) cf).mul (k g (Y.b i) cg)).sub ((k f (Y.b i) cf).mul (k g (Y.a i) cg))).congr fun e => ((h e).2 f g cf cg).trans (by rw [o, mul_one])
  exact Units.continuous_iff.2 ⟨cv, (cv.comp continuous_inv).congr fun e => congrArg Units.val (map_inv u e)⟩
end ProPGrothendieck.SO.W
