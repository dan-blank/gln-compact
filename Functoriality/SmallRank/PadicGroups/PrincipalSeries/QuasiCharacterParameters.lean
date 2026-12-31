import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions Matrix Filter WeilDeligneTheory
open AutomorphicComparison (Rp GLv)

namespace DefiniteUnitaryGroup
variable {x : Pt}

theorem character_apply_one₂ {n : ℕ} (ρ : x.W →* Mat n ℂ) : ch ρ 1 = n := by
  rw [ch, subgroupExtendByZero₃, dif_pos (one_mem _)]
  change (ρ 1).trace = _
  simp

theorem normCharacter_eq_one_of_mem_inertia (hW : T.Weil) (s : ℂ) {g} (hg : g ∈ LocalInertiaGroup x.k x.P) : nrm x.k x.P s g = 1 := by
  rw [nrm, (hW.ker x g ((hW.le x).1 hg)).1.2 hg]; simp

theorem exists_eq_singleton_of_sum_eq_one {α : Type} (M : Multiset α) (f : α → ℂ) (h : ∀ a, ∃ n : ℕ, 0 < n ∧ f a = n)
    (e : (M.map f).sum = 1) : ∃ a, M = {a} := by
  choose n h1 h2 using h
  have e1 : (M.map n).sum = 1 := by
    have : (((M.map n).sum : ℕ) : ℂ) = 1 := by
      rw [Nat.cast_multiset_sum, Multiset.map_map, ← e]; congr 2; exact funext fun a => (h2 a).symm
    exact_mod_cast this
  have e2 := Multiset.card_nsmul_le_sum (s := M.map n) (a := 1) (by
    simp only [Multiset.mem_map]; rintro _ ⟨a, -, rfl⟩; exact h1 a)
  rw [← Multiset.card_eq_one]
  rcases eq_or_ne M 0 with rfl | h
  · simp at e1
  · have := Multiset.card_pos.2 h
    simp only [Multiset.card_map, smul_eq_mul] at e2; omega

theorem quasiCharacterParameter_eq_singleton (hD : T.Dec) {χ : x.Kˣ →* ℂˣ} {a : BoundedIrreducibleWeilCharacter x.k x.P} {t : ℝ}
    (h : a.1 * nrm x.k x.P t = chQ x χ) : parameterOfQuasicharacter x χ = {((a, 0), t)} := by
  obtain ⟨n, hn⟩ := hD.isCh x {(a, t)}
  have := hD.inj x (hD.ex x n _ hn)
  simp only [Multiset.map_singleton, Multiset.sum_singleton, h] at this
  rw [parameterOfQuasicharacter, parameterOfCharacter, this]; rfl

theorem exists_mul_normCharacter_eq_weilCharacter (hW : T.Weil) (hD : T.Dec) (hR : T.Rec) {χ : x.Kˣ →* ℂˣ} (hc : Continuous χ) :
    ∃ (a : BoundedIrreducibleWeilCharacter x.k x.P) (t : ℝ), a.1 * nrm x.k x.P t = chQ x χ := by
  have h := (hR.ch1 x _).2 ⟨χ, hc, rfl⟩
  have e := hD.ex x 1 _ h
  obtain ⟨a, ha⟩ := exists_eq_singleton_of_sum_eq_one (dec x.k x.P (chQ x χ)) (fun a => (a.1.1 * nrm x.k x.P a.2) 1) (fun a => by
    obtain ⟨n, ρ, -, h1, -, h2⟩ := a.1.2
    exact ⟨n, h1.1, by rw [Pi.mul_apply, normCharacter_eq_one_of_mem_inertia hW _ (one_mem _), h2, character_apply_one₂, mul_one]⟩) (by
    obtain ⟨ρ, -, h2⟩ := h
    have := congrFun (e.trans h2) 1
    rw [character_apply_one₂, Nat.cast_one] at this
    rw [← this]
    exact ((map_multiset_sum (Pi.evalAddMonoidHom (fun _ : G => ℂ) 1) _).trans
      (congrArg _ (Multiset.map_map _ _ _))).symm)
  exact ⟨a.1, a.2, by simpa [ha] using e⟩

theorem weilCharacter_apply (χ : x.Kˣ →* ℂˣ) (w : x.W) : chQ x χ w = χ (weilReciprocityMap x w) := by
  rw [chQ, subgroupExtendByZero₃, dif_pos w.2]

theorem v_of_norm {u : x.K} (h : ‖u‖ = 1) : Valued.v u = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.1 h.le) (Valued.toNormedField.one_le_norm_iff.1 h.ge)

noncomputable abbrev chR (ι : Type) [Fintype ι] [DecidableEq ι] (χ : x.Kˣ →* ℂˣ) : Rp (GLv ι x.v) :=
  AutomorphicRepresentationsGL.twC (AutomorphicRepresentationsGL.triv _) (χ.comp GeneralLinearGroup.det)

variable {n : ℕ}
abbrev BorelBlockIndex (n : ℕ) : Type := Fin (AutomorphicRepresentationsGL.borel n).r
def borelBlockEquiv (i : BorelBlockIndex n) : Fin 1 ≃ (AutomorphicRepresentationsGL.borel n).B i :=
  ⟨fun _ => ⟨i, rfl⟩, fun _ => 0, fun _ => Subsingleton.elim _ _, fun a => Subtype.ext a.2.symm⟩

theorem blk_det {A : Type} [CommRing A] {l : ∀ i, GL ((AutomorphicRepresentationsGL.borel n).B i) A} {p : GL (Fin n) A}
    (h : (AutomorphicRepresentationsGL.borel n).HasLeviComponent l p) (i : BorelBlockIndex n) : (l i).val.det = p.val i i := by
  rw [← det_submatrix_equiv_self (borelBlockEquiv i), det_fin_one]
  exact (h.2 i ⟨i, rfl⟩ ⟨i, rfl⟩).symm

theorem piTensorProduct_map_detCharacterRep (χ : BorelBlockIndex n → x.Kˣ →* ℂˣ) (l : ∀ i, GL ((AutomorphicRepresentationsGL.borel n).B i) x.K) :
    (PiTensorProduct.map fun i : BorelBlockIndex n => (chR _ (χ i)).π (l i)) =
      (∏ i, (χ i (GeneralLinearGroup.det (l i)) : ℂ)) • LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.smul_apply,
    LinearMap.id_apply]
  exact (PiTensorProduct.tprod ℂ).map_smul_univ _ y

noncomputable def halfModulusMulChar (χ : BorelBlockIndex n → x.Kˣ →* ℂˣ) (d : BorelBlockIndex n → x.Kˣ) : ℂ :=
  ∏ i : BorelBlockIndex n, (‖(d i).val‖ : ℂ) ^ (AutomorphicRepresentationsGL.borel n).rho i * χ i (d i)

theorem ind_key (χ : BorelBlockIndex n → x.Kˣ →* ℂˣ) (l : ∀ i, GL ((AutomorphicRepresentationsGL.borel n).B i) x.K) (y) :
    (∏ i : BorelBlockIndex n, (‖(l i).val.det‖ : ℂ) ^ ((0 : BorelBlockIndex n → ℂ) i + (AutomorphicRepresentationsGL.borel n).rho i)) •
      (PiTensorProduct.map fun i : BorelBlockIndex n => (chR _ (χ i)).π (l i)) y =
      halfModulusMulChar χ (fun i => GeneralLinearGroup.det (l i)) • y := by
  rw [piTensorProduct_map_detCharacterRep, LinearMap.smul_apply, smul_smul, halfModulusMulChar, Finset.prod_mul_distrib]
  simp only [Pi.zero_apply, zero_add, LinearMap.id_apply]; rfl

theorem mem_Ind (χ : BorelBlockIndex n → x.Kˣ →* ℂˣ)
    (φ : GLv (Fin n) x.v → ⨂[ℂ] i : BorelBlockIndex n, (chR ((AutomorphicRepresentationsGL.borel n).B i) (χ i)).Y) :
    φ ∈ SymplecticTransfer.Ind (AutomorphicRepresentationsGL.borel n) (fun a : x.K => ‖a‖)
      (fun l => PiTensorProduct.map fun i => (chR _ (χ i)).π (l i)) 0 ↔ SymplecticTransfer.FSmooth φ ∧
      ∀ (d : Fin n → x.Kˣ) (p g : GLv (Fin n) x.v), (∀ a b, b < a → p.val a b = 0) →
        (∀ i, p.val i i = d i) → φ (p * g) = halfModulusMulChar χ d • φ g := by
  refine and_congr_right fun _ => ⟨fun h d p g h1 h2 => ?_, fun h l p g hl => ?_⟩
  · have hl : (AutomorphicRepresentationsGL.borel n).HasLeviComponent (fun i => GeneralLinearGroup.scalar _ (d i)) p := ⟨h1, fun i a b => by
      obtain ⟨a, rfl⟩ := a
      obtain ⟨b, hb⟩ := b
      obtain rfl : b = a := hb
      exact (h2 b).trans (by simp; rfl)⟩
    refine (h _ p g hl).trans ((ind_key χ _ _).trans ?_)
    congr 2
    exact funext fun i => Units.ext ((blk_det hl i).trans (h2 i))
  · exact (h _ p g hl.1 fun i => (blk_det hl i).symm).trans (ind_key χ l _).symm

end DefiniteUnitaryGroup
