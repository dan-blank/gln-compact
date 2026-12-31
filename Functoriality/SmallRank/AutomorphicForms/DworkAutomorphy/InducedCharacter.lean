import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CyclotomicCyclicStep
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TrivialCharacter
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace CyclotomicCyclicStep
variable {l N n u : ℕ} [Fact l.Prime] {K : Fld}

lemma u_ne (par : Par N n u) (j : ℕ) : (u : ZMod N) ^ j ≠ 0 := fun e => by
  have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
  have h6 : ((u : ZMod N) ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, h5, one_pow]
  rw [e, zero_pow par.np.ne_zero] at h6
  have : Fact (1 < N) := ⟨by have := par.three; omega⟩
  exact zero_ne_one h6

lemma a_ne (par : Par N n u) {b : ZMod N} (hb : MemPowersMod N n u (-b)) (k : ZMod N) : lab N n u k + b ≠ 0 := fun e => by
  obtain ⟨j, hjn, hj⟩ := hb
  have e1 : lab N n u k = (u : ZMod N) ^ j := by rw [← hj]; exact eq_neg_of_add_eq_zero_left e
  unfold lab at e1
  split_ifs at e1 with h
  · exact u_ne par j e1.symm
  · exact h (.inr ⟨j, hjn, e1⟩)

lemma hom_conj {H : Subgroup G} {A : Type} [CommGroup A] {θ : G → A} (hθ : IsHom H θ) {m y : G}
    (hm : m ∈ H) (hy : y ∈ H) : θ (m * y * m⁻¹) = θ y := by
  have h1 : θ 1 = 1 := by
    have := hθ 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have h2 : θ m * θ m⁻¹ = 1 := by rw [← hθ _ hm _ (inv_mem hm), mul_inv_cancel, h1]
  rw [hθ _ (mul_mem hm hy) _ (inv_mem hm), hθ _ hm _ hy, mul_comm (θ m), mul_assoc, h2, mul_one]

lemma kummerCocycle_conj_eq_inv {t γ : Qb} {c g : G} (hN : 0 < N) (hc : GreenbergWilesCohomology.Conj c) (ht : ∀ c', GreenbergWilesCohomology.Conj c' → c' t = t) (t0 : t ≠ 0)
    (hγ : γ ^ N = t) (hgt : g t = t) (hg : g ∈ Gal (cyc N)) :
    (c * g * c⁻¹) γ / γ = (g γ / γ)⁻¹ ∧ (g γ / γ) ^ N = 1 := by
  have γ0 : γ ≠ 0 := fun e => t0 (by rw [← hγ, e, zero_pow hN.ne'])
  have ci : c⁻¹ = c := hf.conj_inv hc
  have hz : (g γ / γ) ^ N = 1 := by rw [div_pow, ← map_pow, hγ, hgt, div_self t0]
  refine ⟨?_, hz⟩
  set z := g γ / γ with hzd
  have gγ : g γ = z * γ := by rw [hzd]; field_simp
  have z0 : z ≠ 0 := fun e => by rw [e, zero_pow hN.ne'] at hz; exact zero_ne_one hz
  set γ' := c γ with hγ'
  have hγ'0 : γ' ≠ 0 := by simpa [hγ'] using γ0
  have hξ : (γ' / γ) ^ N = 1 := by rw [div_pow, hγ', ← map_pow, hγ, ht c hc, div_self t0]
  have gγ' : g γ' = z * γ' := by
    have e1 : γ' = (γ' / γ) * γ := by field_simp
    have e2 : g (γ' / γ) = γ' / γ := mem_Gal_cyc.1 hg _ hξ
    calc g γ' = g ((γ' / γ) * γ) := by rw [← e1]
      _ = (γ' / γ) * (z * γ) := by rw [map_mul, e2, gγ]
      _ = z * γ' := by field_simp
  have cc : c (c γ) = γ := by
    have := congrArg (fun f : G => f γ) (hf.conj_sq hc)
    simpa [AlgEquiv.mul_apply] using this
  have cz : c z = z⁻¹ := SolubleExtensionTower.conj_root hc hN hz
  have : (c * g * c⁻¹) γ = z⁻¹ * γ := by
    rw [ci, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hγ', gγ', map_mul, cz, hγ', cc]
  rw [this]
  field_simp

lemma rep_mul {H H' : Subgroup G} {θ χ : G → (Ol l)ˣ} (hle : H' ≤ H) (hθ : IsRep H' (c1 θ)) (hχ : IsRep H (c1 χ)) :
    IsRep H' (c1 fun g => θ g * χ g) := by
  have e : (c1 fun g => θ g * χ g) = TensorProductLifting.tw (c1 θ) χ := by
    funext g
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    obtain rfl : i = j := Subsingleton.elim _ _
    simp [TensorProductLifting.tw, TensorProductLifting.dg, mul_comm]
  rw [e]
  exact AutomorphicRepresentationsGL.rep_tw hθ (TensorProductLifting.isRep_diagonalCharacters_iff.1 (hu.isRep_mono hle hχ) 0)

variable {M : Fld} {σ : Fin n → G} {θ χ : G → (Ol l)ˣ} {W0 W₁ : Rep n (Ol l)}

lemma ind_tw (hχ : IsHom (Gal K) χ) (hMK : Gal M ≤ Gal K) (hσ : ∀ i, σ i ∈ Gal K) (I : TensorProductLifting.IsInd K M σ θ W0)
    (I1 : TensorProductLifting.IsInd K M σ (fun g => θ g * χ g) W₁) {g : G} (hg : g ∈ Gal K) :
    TensorProductLifting.tw W0 χ g = TensorProductLifting.dg (fun i _ => χ (σ i)) 1 * W₁ g * (TensorProductLifting.dg (fun i _ => χ (σ i)) 1)⁻¹ := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  have hD : ((TensorProductLifting.dg (fun i _ => χ (σ i)) (1 : G) : GL (Fin n) (Ol l))⁻¹).val =
      Matrix.diagonal fun i => ((χ (σ i))⁻¹ : (Ol l)ˣ).val := rfl
  have hD' : (TensorProductLifting.dg (fun i _ => χ (σ i)) (1 : G) : GL (Fin n) (Ol l)).val =
      Matrix.diagonal fun i => (χ (σ i)).val := rfl
  rw [Units.val_mul, Units.val_mul, hD, hD', Matrix.mul_diagonal, Matrix.diagonal_mul, I1 g hg i j]
  have hT : (TensorProductLifting.tw W0 χ g).val i j = (χ g).val * (W0 g).val i j := by
    simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul]
  rw [hT, I g hg i j]
  split_ifs with h
  · have hx : χ ((σ i)⁻¹ * g * σ j) = (χ (σ i))⁻¹ * χ g * χ (σ j) := by
      have h1 : χ (σ i) * χ (σ i)⁻¹ = 1 := by
        rw [← hχ _ (hσ i) _ (inv_mem (hσ i)), mul_inv_cancel]
        have := hχ 1 (one_mem _) 1 (one_mem _)
        rw [mul_one] at this
        exact mul_eq_left.1 this.symm
      rw [hχ _ (mul_mem (inv_mem (hσ i)) hg) _ (hσ j), hχ _ (inv_mem (hσ i)) _ hg]
      rw [eq_inv_of_mul_eq_one_right h1]
    rw [Units.val_mul, hx]
    simp only [Units.val_mul]
    have a1 : (χ (σ i)).val * ((χ (σ i))⁻¹).val = 1 := by simp
    have a2 : (χ (σ j)).val * ((χ (σ j))⁻¹).val = 1 := by simp
    linear_combination (-(χ g).val * (θ ((σ i)⁻¹ * g * σ j)).val * (χ (σ j)).val * ((χ (σ j))⁻¹).val) * a1 +
      (-(χ g).val * (θ ((σ i)⁻¹ * g * σ j)).val) * a2
  · simp

lemma iso_tw (hχ : IsHom (Gal K) χ) (hMK : Gal M ≤ Gal K) (hσ : ∀ i, σ i ∈ Gal K) (I : TensorProductLifting.IsInd K M σ θ W0)
    (I1 : TensorProductLifting.IsInd K M σ (fun g => θ g * χ g) W₁) {R : Rep n (Ol l)} {X : GL (Fin n) (Ol l)}
    (hX : ∀ g ∈ Gal K, R g = X * W0 g * X⁻¹) : Iso (Gal K) W₁ (TensorProductLifting.tw R χ) := by
  refine ⟨X * TensorProductLifting.dg (fun i _ => χ (σ i)) 1, fun g hg => ?_⟩
  have h1 : TensorProductLifting.tw R χ g = X * TensorProductLifting.tw W0 χ g * X⁻¹ := by
    apply Units.ext
    have hs : (TensorProductLifting.dg (fun _ => χ) g : GL (Fin n) (Ol l)).val = (χ g).val • (1 : Matrix (Fin n) (Fin n) (Ol l)) := by
      refine Matrix.ext fun i j => ?_
      simp [TensorProductLifting.dg, Matrix.diagonal_apply, Matrix.one_apply]
    simp only [TensorProductLifting.tw, Units.val_mul, hX g hg, hs]
    simp [Matrix.mul_assoc]
  rw [h1, ind_tw hχ hMK hσ I I1 hg]
  group

def tch (σ : Fin n → G) (ϕ : G → (Ol l)ˣ) : Fin n → G → (Ol l)ˣ := fun i h => ϕ ((σ i)⁻¹ * h * σ i)

lemma W_diag {ϕ : G → (Ol l)ˣ} (hMK : Gal M ≤ Gal K) (hcn : Gal M ≤ Gal (cyc N)) (hσ : ∀ i, σ i ∈ Gal K)
    (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal M, g * x * g⁻¹ ∈ Gal M)
    (hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j) (I1 : TensorProductLifting.IsInd K M σ ϕ W₁) {g : G}
    (hg : g ∈ Gal M) : W₁ g = TensorProductLifting.dg (tch σ ϕ) g := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  have hd : (TensorProductLifting.dg (tch σ ϕ) g : GL (Fin n) (Ol l)).val = Matrix.diagonal fun i => (tch σ ϕ i g).val := rfl
  rw [hd]
  by_cases h : i = j
  · subst h
    have hm : (σ i)⁻¹ * g * σ i ∈ Gal M := by simpa using hnor _ (inv_mem (hσ i)) g hg
    rw [I1 g (hMK hg) i i, if_pos hm]
    simp [tch]
  · rw [FrobeniusMonomialShape.diag_cyc hcn hinj I1 (hMK hg) (hcn hg) i j h]
    simp [Matrix.diagonal_apply, h]

end CyclotomicCyclicStep
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace CyclotomicCyclicStep
set_option backward.isDefEq.respectTransparency false
variable {l n : ℕ} [Fact l.Prime]

def uc (j : Qb →+* Ql l) (a : G → (Ol l)ˣ) : PadicHodge.Γ l → (Ql l)ˣ := fun γ =>
  Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom (a (PadicHodge.res j γ))

lemma pullback_diagonalRep (j : Qb →+* Ql l) (a : Fin n → G → (Ol l)ˣ) :
    PadicHodge.localPullbackRep j (TensorProductLifting.dg a) = PadicHodge.dgL fun i => uc j (a i) := by
  funext γ
  apply Units.ext
  refine Matrix.ext fun x y => ?_
  simp [PadicHodge.localPullbackRep, PadicHodge.dgL, uc, gen, TensorProductLifting.dg, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma res_comp (j : Qb →+* Ql l) (σ : G) (γ : PadicHodge.Γ l) :
    PadicHodge.res (j.comp (σ : Qb →+* Qb)) γ = σ⁻¹ * PadicHodge.res j γ * σ := by
  refine AlgEquiv.ext fun x => ?_
  have h1 := PadicHodge.res_spec (j.comp (σ : Qb →+* Qb)) γ x
  have h2 := PadicHodge.res_spec j γ (σ x)
  have h3 : σ (PadicHodge.res (j.comp (σ : Qb →+* Qb)) γ x) = PadicHodge.res j γ (σ x) := by
    apply j.injective
    rw [h2]
    simpa using h1
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← h3, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

lemma localSubgroup_comp_conj₂ {K M : Fld} {j : Qb →+* Ql l} {σ : G} {P : Ideal Zb} (hσ : σ ∈ Gal K) (hMK : Gal M ≤ Gal K)
    (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal M, g * x * g⁻¹ ∈ Gal M) :
    PadicHodge.localGaloisComap (j.comp (σ : Qb →+* Qb)) M (σ⁻¹ • P) = PadicHodge.localGaloisComap j M P := by
  ext γ
  simp only [PadicHodge.localGaloisComap, Subgroup.mem_comap, res_comp]
  set r := PadicHodge.res j γ
  have D : σ⁻¹ * r * σ ∈ Dec (σ⁻¹ • P) ↔ r ∈ Dec P := by
    simp only [Dec, MulAction.mem_stabilizer_iff, mul_smul, smul_inv_smul, smul_left_cancel_iff]
  have Gm : σ⁻¹ * r * σ ∈ Gal M ↔ r ∈ Gal M := ⟨fun h => by
    simpa [mul_assoc] using hnor σ hσ _ h, fun h => by simpa using hnor _ (inv_mem hσ) r h⟩
  simp only [AutomorphyLiftingStatement.loc, Subgroup.mem_inf, D, Gm]

lemma ind_comp {j : Qb →+* Ql l} {P : Ideal Zb} (hj : PadicHodge.Ind j P) (σ : G) :
    PadicHodge.Ind (j.comp (σ : Qb →+* Qb)) (σ⁻¹ • P) := fun x => by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, hj]
  rfl

lemma ind_uniq {j : Qb →+* Ql l} {P P' : Ideal Zb} (h : PadicHodge.Ind j P) (h' : PadicHodge.Ind j P') : P = P' :=
  Ideal.ext fun x => by rw [h x, h' x]

variable {K M : Fld} {σ : Fin n → G} {ϕ : G → (Ol l)ˣ} {W₁ R : Rep n (Ol l)}

theorem loc_dat (hL : PadicHodge.T.HodgeTateDeRhamProperties l) (hT : PadicHodge.T.Trans l) (fM : FiniteDimensional ℚ M) (hMK : Gal M ≤ Gal K)
    (hiso : Iso (Gal K) W₁ R) (hdiag : ∀ g ∈ Gal M, W₁ g = TensorProductLifting.dg (tch σ ϕ) g)
    {P : Ideal Zb} {j : Qb →+* Ql l} (hj : PadicHodge.Ind j P)
    (hcr : PadicHodge.D.cris n l K P R) (hdr : PadicHodge.D.dR n l K P R (eta l n)) (hK : FiniteDimensional ℚ K) :
    (∀ i, PadicHodge.Crys (PadicHodge.localGaloisComap j M P) (PadicHodge.dgL fun _ : Fin 1 => uc j (tch σ ϕ i)) ∧
      PadicHodge.DeR (PadicHodge.localGaloisComap j M P) (PadicHodge.dgL fun _ : Fin 1 => uc j (tch σ ϕ i))) ∧
    PadicHodge.HasHT (PadicHodge.localGaloisComap j M P) (PadicHodge.dgL fun i => uc j (tch σ ϕ i)) 1 (Finset.univ.val.map fun i : Fin n => (i.val : ℤ)) ∧
    IsOpen (PadicHodge.localGaloisComap j M P : Set (PadicHodge.Γ l)) := by
  obtain ⟨Y, hY⟩ := hiso
  have op := (hT.op P j M hj fM).1
  have cr : PadicHodge.Crys (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j R) := hcr.2 j hj
  have dR := hdr.2 j hj
  have key : ∀ g ∈ PadicHodge.localGaloisComap j M P, PadicHodge.dgL (fun i => uc j (tch σ ϕ i)) g =
      gn Y⁻¹ * PadicHodge.localPullbackRep j R ((1 : PadicHodge.Γ l)⁻¹ * g * 1) * (gn Y⁻¹)⁻¹ := fun g hg => by
    have hgM : PadicHodge.res j g ∈ Gal M := hg.2
    have e : PadicHodge.localPullbackRep j (TensorProductLifting.dg (tch σ ϕ)) g = PadicHodge.dgL (fun i => uc j (tch σ ϕ i)) g := by rw [pullback_diagonalRep]
    rw [← e]
    simp only [inv_one, one_mul, mul_one, PadicHodge.localPullbackRep, gen, gn]
    rw [← hdiag _ hgM, hY _ (hMK hgM)]
    simp only [map_mul, map_inv]
    group
  have rs := hL.res n (PadicHodge.localGaloisComap j K P) (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j R) (PadicHodge.dgL fun i => uc j (tch σ ϕ i))
    (gn Y⁻¹) 1 op (fun g hg => by simpa using (show g ∈ PadicHodge.localGaloisComap j K P from ⟨hg.1, hMK hg.2⟩)) key
  have c' := rs.1 cr
  have d' := rs.2.2.1 dR.1
  have ht := rs.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ dR.1)
  have dg := hL.diag n _ (fun i => uc j (tch σ ϕ i)) op
  refine ⟨fun i => ⟨dg.1.1 c' i, dg.2.1.1 d' i⟩, ?_, op⟩
  refine (ht.2 1 _).1 ?_
  rw [mul_one]
  exact dR.2

theorem ht_data (hL : PadicHodge.T.HodgeTateDeRhamProperties l) (hT : PadicHodge.T.Trans l) (fK : FiniteDimensional ℚ K)
    (fM : FiniteDimensional ℚ M) (hMK : Gal M ≤ Gal K) (hn : 0 < n) (hσK : ∀ i, σ i ∈ Gal K)
    (hσ0 : σ ⟨0, hn⟩ = 1) (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal M, g * x * g⁻¹ ∈ Gal M)
    (hϕ : IsRep (Gal M) (c1 ϕ)) (hiso : Iso (Gal K) W₁ R) (hdiag : ∀ g ∈ Gal M, W₁ g = TensorProductLifting.dg (tch σ ϕ) g)
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P R ∧ PadicHodge.D.dR n l K P R (eta l n)) :
    ∃ w : (Qb →+* Ql l) → ℤ,
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l M P (c1 ϕ) ∧
        PadicHodge.D.dR 1 l M P (c1 ϕ) fun j => {w j}) ∧
      ∀ j : Qb →+* Ql l, (Finset.univ.val.map fun i => w (j.comp (σ i : Qb →+* Qb))) =
        Finset.univ.val.map fun i : Fin n => (i.val : ℤ) := by
  have pull : ∀ (j : Qb →+* Ql l) (a : G → (Ol l)ˣ), PadicHodge.localPullbackRep j (c1 a) = PadicHodge.dgL fun _ : Fin 1 => uc j a :=
    fun j a => pullback_diagonalRep j fun _ => a
  have t0 : ∀ j, uc j (tch σ ϕ ⟨0, hn⟩) = uc j ϕ := fun j => by
    funext γ
    simp [uc, tch, hσ0]
  have ex : ∀ j : Qb →+* Ql l, ∃ a : ℤ, ∀ P : Ideal Zb, PadicHodge.Ind j P →
      PadicHodge.HasHT (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j (c1 ϕ)) 1 {a} := fun j => by
    obtain ⟨P, hP, hl, hj⟩ := hT.ind j
    obtain ⟨hc, hd⟩ := hloc P hP hl
    obtain ⟨h1, -, -⟩ := loc_dat hL hT fM hMK hiso hdiag hj hc hd fK
    have h2 := (h1 ⟨0, hn⟩).2
    rw [t0] at h2
    obtain ⟨-, h3⟩ := hL.hodgeTateOfDeRham _ _ _ h2
    obtain ⟨m, hm, h4⟩ := h3 1
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hm
    refine ⟨a, fun P' hj' => ?_⟩
    rw [← ind_uniq hj hj', pull]
    exact h4
  choose w hw using ex
  refine ⟨w, fun P hP hl => ?_, fun j => ?_⟩
  · obtain ⟨hc, hd⟩ := hloc P hP hl
    have lc : PadicHodge.Loc l M P (c1 ϕ) := ⟨fM, hP, hl, hϕ.mono inf_le_right⟩
    refine ⟨⟨lc, fun j hj => ?_⟩, lc, fun j hj => ⟨?_, hw j P hj⟩⟩
    all_goals
      obtain ⟨h1, -, -⟩ := loc_dat hL hT fM hMK hiso hdiag hj hc hd fK
      have h2 := h1 ⟨0, hn⟩
      rw [t0] at h2
      rw [pull]
    · exact h2.1
    · exact h2.2
  · obtain ⟨P, hP, hl, hj⟩ := hT.ind j
    obtain ⟨hc, hd⟩ := hloc P hP hl
    obtain ⟨h1, h2, op⟩ := loc_dat hL hT fM hMK hiso hdiag hj hc hd fK
    have hi : ∀ i, PadicHodge.HasHT (PadicHodge.localGaloisComap j M P) (PadicHodge.dgL fun _ : Fin 1 => uc j (tch σ ϕ i)) 1 {w (j.comp (σ i : Qb →+* Qb))} :=
      fun i => by
        have h3 := hw _ _ (ind_comp hj (σ i))
        rw [localSubgroup_comp_conj₂ (hσK i) hMK hnor, pull] at h3
        have e : uc (j.comp (σ i : Qb →+* Qb)) ϕ = uc j (tch σ ϕ i) := by
          funext γ
          simp [uc, tch, res_comp]
        rwa [e] at h3
    have h4 := (hL.diag n _ (fun i => uc j (tch σ ϕ i)) op).2.2 1 (fun i => w (j.comp (σ i : Qb →+* Qb)))
      fun i => ⟨hL.hodgeTateOfDeRham _ _ _ (h1 i).2, hi i⟩
    exact Multiset.ext.2 fun i => by rw [h4 i, h2 i]

end CyclotomicCyclicStep
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace CyclotomicCyclicStep
variable {l N n u : ℕ} [Fact l.Prime] {K : Fld}

variable {M : Fld} {σ : Fin n → G} {ϕ : G → (Ol l)ˣ} {W₁ R : Rep n (Ol l)}

lemma one_ind (hn : 0 < n) (hσ0 : σ ⟨0, hn⟩ = 1) (I1 : TensorProductLifting.IsInd K M σ ϕ W₁) {g : G} (hg : g ∈ Gal K)
    (h : W₁ g = 1) : g ∈ Gal M ∧ ϕ g = 1 := by
  have e := I1 g hg ⟨0, hn⟩ ⟨0, hn⟩
  rw [h, hσ0] at e
  simp only [inv_one, one_mul, mul_one, Units.val_one, Matrix.one_apply_eq] at e
  by_cases hM : g ∈ Gal M
  · refine ⟨hM, Units.ext ?_⟩
    rw [if_pos hM] at e
    exact e.symm
  · rw [if_neg hM] at e
    exact absurd e one_ne_zero

lemma one_iso {H : Subgroup G} (hiso : Iso H W₁ R) {g : G} (hg : g ∈ H) (h : R g = 1) : W₁ g = 1 := by
  obtain ⟨Y, hY⟩ := hiso
  have := hY g hg
  rw [h] at this
  have h2 : Y * W₁ g = Y := by
    have := congrArg (· * Y) this
    simpa using this.symm
  simpa using h2

end CyclotomicCyclicStep
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace CyclotomicCyclicStep

variable {l N n u : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

lemma prime_in {P : Ideal Zb} (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have := hP
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  refine ⟨p, hp, ?_⟩
  have : (p : ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
  simpa [Ideal.mem_comap] using this

end CyclotomicCyclicStep

end DworkFamily

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.RootOfUnityExponent
open PolarisedDeformation DworkFamily DworkFamily.CyclotomicCyclicStep
variable {l N n u : ℕ} [Fact l.Prime] {K : Fld}

lemma one_lt (par : Par N n u) : 1 < N := by have := par.three; omega

lemma ex_prim (hN : 1 < N) : ∃ ζ : Qb, IsPrimitiveRoot ζ N := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb N

lemma actsOnRootsOfUnityByPow_unique_of_one_lt (hN : 1 < N) {g : G} {a b : ZMod N} (ha : ActsOnRootsOfUnityByPow N g a) (hb : ActsOnRootsOfUnityByPow N g b) : a = b := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h : ζ ^ a.val = ζ ^ b.val := by rw [← ha ζ hζ.pow_eq_one, hb ζ hζ.pow_eq_one]
  exact ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

lemma actsByPow_one_of_mem_gal_cyclotomic (hN : 1 < N) {g : G} (h : g ∈ Gal (cyc N)) : ActsOnRootsOfUnityByPow N g 1 := fun z hz => by
  have : Fact (1 < N) := ⟨hN⟩
  rw [mem_Gal_cyc.1 h z hz, ZMod.val_one, pow_one]

lemma mem_gal_cyclotomic_of_actsByPow_one (hN : 1 < N) {g : G} (h : ActsOnRootsOfUnityByPow N g 1) : g ∈ Gal (cyc N) := mem_Gal_cyc.2 fun z hz => by
  have : Fact (1 < N) := ⟨hN⟩
  rw [h z hz, ZMod.val_one, pow_one]

lemma ex_i (par : Par N n u) (hK0 : K0 N n u ≤ K) {g : G} (hg : g ∈ Gal K) :
    ∃ i : Fin n, ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i.val) := by
  obtain ⟨a, ⟨j, hj, e⟩, ha⟩ := DworkFamily.G.k0a N n u par g (Gal_anti hK0 hg)
  exact ⟨⟨j, hj⟩, e ▸ ha⟩

lemma sig_inj (hN : 1 < N) (hu : orderOf (u : ZMod N) = n) {σ : Fin n → G}
    (hσ : ∀ i : Fin n, ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) {i j : Fin n}
    (h : (σ i)⁻¹ * σ j ∈ Gal (cyc N)) : i = j := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h1 := mem_Gal_cyc.1 h ζ hζ.pow_eq_one
  have h2 : σ j ζ = σ i ζ := by
    have := congrArg (σ i) h1
    rwa [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
  rw [hσ j ζ hζ.pow_eq_one, hσ i ζ hζ.pow_eq_one] at h2
  have h3 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
  have h4 : (u : ZMod N) ^ j.val = (u : ZMod N) ^ i.val := ZMod.val_injective N h3
  have h5 := pow_injOn_Iio_orderOf (x := (u : ZMod N)) (by simp [hu])
    (by simp [hu]) h4
  exact (Fin.ext h5).symm

lemma n_lt (par : Par N n u) : n + 1 ≤ N := by
  have hN := one_lt par
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  have hu : IsUnit (u : ZMod N) := by
    have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
    exact (isUnit_pow_iff par.np.ne_zero).1 (h5 ▸ isUnit_one)
  obtain ⟨v, hv⟩ := hu
  have h1 : orderOf v = n := by rw [← orderOf_units, hv, par.ord]
  have h2 : orderOf v ∣ Nat.card (ZMod N)ˣ := orderOf_dvd_natCard v
  have h3 : Nat.card (ZMod N)ˣ = N.totient := by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have h4 := Nat.le_of_dvd (Nat.totient_pos.2 (zero_lt_one.trans hN)) (h3 ▸ h2)
  have h5 := Nat.totient_lt N hN
  omega

lemma cos_M (par : Par N n u) (hN : 1 < N) (hK0 : K0 N n u ≤ K) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) :
    ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal (K ⊔ cyc N) := by
  intro g hg
  have hc : ∀ j, (σ j)⁻¹ * g ∈ Gal (K ⊔ cyc N) → (σ j)⁻¹ * g ∈ Gal (cyc N) := fun j h => Gal_sup_le_right h
  obtain ⟨i, hi⟩ := ex_i par hK0 hg
  refine ⟨i, ?_, fun j hj => ?_⟩
  · refine mem_Gal_sup.2 ⟨mul_mem (inv_mem (hσ i).1) hg, mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [AlgEquiv.mul_apply, hi z hz, ← (hσ i).2 z hz, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · have h1 : (σ i)⁻¹ * g ∈ Gal (cyc N) := mem_Gal_cyc.2 fun z hz => by
      rw [AlgEquiv.mul_apply, hi z hz, ← (hσ i).2 z hz, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have h2 := mul_mem h1 (inv_mem (hc j hj))
    have : (σ i)⁻¹ * σ j ∈ Gal (cyc N) := by simpa [mul_assoc] using h2
    exact (sig_inj hN par.ord (fun i => (hσ i).2) this).symm

lemma key_fd (par : Par N n u) (hN : 1 < N) (hK0 : K0 N n u ≤ K) {g : G}
    (hg : g ∈ Gal (kp (K ⊔ cyc N))) (hgK : g ∈ Gal K) : g ∈ Gal (K ⊔ cyc N) := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have ζ0 : ζ ≠ 0 := hζ.ne_zero (zero_lt_one.trans hN).ne'
  have hζM : ζ ∈ (K ⊔ cyc N : Fld) :=
    (le_sup_right : cyc N ≤ K ⊔ cyc N) (IntermediateField.subset_adjoin _ _ hζ.pow_eq_one)
  have hy : ζ + ζ⁻¹ ∈ kp (K ⊔ cyc N) := hf.mem_maximalRealSubfield_iff₂.2 ⟨add_mem hζM (inv_mem hζM), fun c hc => by
    rw [map_add, map_inv₀, SolubleExtensionTower.conj_root hc (zero_lt_one.trans hN) hζ.pow_eq_one, inv_inv, add_comm]⟩
  have fix := mem_Gal.1 hg _ hy
  rw [map_add, map_inv₀] at fix
  set w := g ζ with hw
  have w0 : w ≠ 0 := by simpa [hw] using ζ0
  have e : (w - ζ) * (w - ζ⁻¹) = 0 := by
    field_simp at fix ⊢
    linear_combination fix
  obtain ⟨i, hi⟩ := ex_i par hK0 hgK
  have hiζ := hi ζ hζ.pow_eq_one
  set a : ZMod N := (u : ZMod N) ^ i.val with ha
  have h3 : 3 ≤ N := par.three
  rcases mul_eq_zero.1 e with h | h
  · have h1 : ζ ^ a.val = ζ ^ 1 := by rw [← hiζ, pow_one, ← hw]; exact sub_eq_zero.1 h
    have h2 : a.val = 1 := hζ.pow_inj (ZMod.val_lt _) (by omega) h1
    refine mem_Gal_sup.2 ⟨hgK, mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [hi z hz, h2, pow_one]
  · exfalso
    have h1 : ζ ^ (a.val + 1) = 1 := by
      rw [pow_succ, ← hiζ, ← hw, sub_eq_zero.1 h, inv_mul_cancel₀ ζ0]
    have h2 : ((a.val + 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hζ.dvd_of_pow_eq_one _ h1)
    have h3' : a = -1 := by
      have : a + 1 = 0 := by simpa using h2
      exact eq_neg_of_add_eq_zero_left this
    have un : a ^ n = 1 := by
      have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
      rw [ha, ← pow_mul, mul_comm, pow_mul, h5, one_pow]
    have odd : Odd n := par.np.odd_of_ne_two par.n2
    rw [h3', odd.neg_one_pow] at un
    have h4 : ((2 : ℕ) : ZMod N) = 0 := by
      have : (2 : ZMod N) = 0 := by linear_combination -un
      exact_mod_cast this
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h4)
    omega

theorem fd_M (par : Par N n u) (hN : 1 < N) (hK : Fd K) (hK0 : K0 N n u ≤ K) : Fd (K ⊔ cyc N) := by
  have fK := hK.1.fd
  have fC : FiniteDimensional ℚ (cyc N) := M.MonodromyTraceIdentity.fd_cyc (zero_lt_one.trans hN)
  have kL : Gal (kp (K ⊔ cyc N)) ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono le_sup_left)
  have key := fun g hg hgK => key_fd (g := g) par hN hK0 hg hgK
  refine ⟨⟨hf.totallyReal_maximalRealSubfield₂ _, inf_le_left, inferInstance, fun g hg h hh gn hn => ?_, fun c hc m => ?_,
    fun P _ g hg => ?_⟩, ?_, ?_⟩
  · exact key _ (mul_mem hg hh) (hK.1.two g (kL hg) h (kL hh) (fun z => gn (key g hg z))
      (fun z => hn (key h hh z)))
  · exact hK.1.cx c hc (Gal_anti le_sup_left m)
  · exact key g hg.2 (hK.1.unr P ‹_› ⟨hg.1, kL hg.2⟩)
  · obtain ⟨E, a, b, c⟩ := hK.2.1
    exact ⟨E, a, b.trans le_sup_left, c⟩
  · obtain ⟨m, x, a, b, c⟩ := hK.2.2
    exact ⟨m, x, a, (le_sup_left : K ≤ K ⊔ cyc N) b, c⟩

theorem step_M (par : Par N n u) (hN : 1 < N) (hK : Fd K) (hK0 : K0 N n u ≤ K) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val))
    (hram : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal K ≤ Gal (K ⊔ cyc N)) :
    Step n K (K ⊔ cyc N) := by
  have ex : ∀ g ∈ Gal K, ∃ i : ℕ, ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i) := fun g hg => by
    obtain ⟨i, hi⟩ := ex_i par hK0 hg
    exact ⟨i.val, hi⟩
  let e : G → ℕ := fun g => if h : g ∈ Gal K then (ex g h).choose else 0
  have he : ∀ g (h : g ∈ Gal K), ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ e g) := fun g h => by
    simp only [e, dif_pos h]
    exact (ex g h).choose_spec
  have mod : ∀ a b : ℕ, (u : ZMod N) ^ a = (u : ZMod N) ^ b → (a : ZMod n) = b := fun a b h => by
    have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
    obtain ⟨v, hv⟩ : IsUnit (u : ZMod N) := (isUnit_pow_iff par.np.ne_zero).1 (h5 ▸ isUnit_one)
    have h6 : v ^ a = v ^ b := Units.ext (by simpa [hv] using h)
    rw [pow_eq_pow_iff_modEq, ← orderOf_units, hv, par.ord] at h6
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h6
  have mod' : ∀ a : ℕ, (a : ZMod n) = 0 → (u : ZMod N) ^ a = 1 := fun a h => by
    rw [← orderOf_dvd_iff_pow_eq_one, par.ord]
    exact (ZMod.natCast_eq_zero_iff _ _).1 h
  refine ⟨hK, fd_M par hN hK hK0, par.np, le_sup_left,
    ⟨fun g => Multiplicative.ofAdd ((e g : ℕ) : ZMod n), fun a ha b hb => ?_, fun g hg => ?_, ?_⟩, ?_⟩
  · have h1 := actsOnRootsOfUnityByPow_mul₂ (zero_lt_one.trans hN) (he a ha) (he b hb)
    rw [← pow_add] at h1
    have h2 := actsOnRootsOfUnityByPow_unique_of_one_lt hN (he _ (mul_mem ha hb)) h1
    beta_reduce
    rw [← ofAdd_add, mod _ _ h2]
    push_cast
    rfl
  · constructor
    · intro h
      have h0 : ((e g : ℕ) : ZMod n) = 0 := Multiplicative.ofAdd.injective h
      have h1 := he g hg
      rw [mod' _ h0] at h1
      exact mem_Gal_sup.2 ⟨hg, mem_gal_cyclotomic_of_actsByPow_one hN h1⟩
    · intro h
      have h1 := actsOnRootsOfUnityByPow_unique_of_one_lt hN (he g hg) (actsByPow_one_of_mem_gal_cyclotomic hN (Gal_sup_le_right h))
      have h2 := mod (e g) 0 (by simpa using h1)
      simp only [Nat.cast_zero] at h2
      beta_reduce
      rw [h2]
      rfl
  · have h1 : 1 < n := par.np.one_lt
    refine ⟨σ ⟨1, h1⟩, (hσ _).1, ?_⟩
    have h2 := actsOnRootsOfUnityByPow_unique_of_one_lt hN (he _ (hσ ⟨1, h1⟩).1) (hσ ⟨1, h1⟩).2
    have h3 := mod _ _ h2
    beta_reduce
    rw [h3]
    simp
  · exact hram


lemma a_sum (par : Par N n u) (hN : 1 < N) (b : ZMod N) :
    ∑ i : Fin N, (lab N n u (i.val : ZMod N) + b) = 0 := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  rw [Finset.sum_add_distrib, M.TwistedCountIntegrality.sum_fin par]
  simp

lemma inducing_char_conj_dual {jl : Qb →+* Ql l} (J : Jac l jl) (par : Par N n u) (hN : 1 < N) (hlN : ¬ l ∣ N)
    (hK0 : K0 N n u ≤ K) (fM : Fd (K ⊔ cyc N)) {t : Qb} (htK : t ∈ kp K) (t0 : t ≠ 0)
    {θ χ : G → (Ol l)ˣ} {b e : ZMod N} (hb : MemPowersMod N n u (-b)) (hθ : IsRep (Gal (K ⊔ cyc N)) (c1 θ))
    (hform : ∀ γ : Qb, γ ^ N = t → ∀ g ∈ Gal (K ⊔ cyc N), ((θ g : Ol l) : Ql l) =
        ((J.th N N (fun i => lab N n u (i.val : ZMod N) + b) g : Ol l) : Ql l) * jl (g γ / γ) ^ e.val)
    (hχd : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
      ((χ g : Ol l) : Ql l) * ((χ (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1)) :
    ∀ s ∈ Gal (kp (K ⊔ cyc N)), s ∉ Gal (K ⊔ cyc N) → ∀ g ∈ Gal (K ⊔ cyc N),
      eps l g ^ (2 * hf n) * ((((θ g * χ g : (Ol l)ˣ) : Ol l) : Ql l) *
        (((θ (s * g * s⁻¹) * χ (s * g * s⁻¹) : (Ol l)ˣ) : Ol l) : Ql l)) = 1 := by
  intro s hs hsM g hg
  set a : Fin N → ZMod N := fun i => lab N n u (i.val : ZMod N) + b with ha
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  have hθh := hi.c1_hom hθ
  obtain ⟨c, hc⟩ := hu.conj_ex
  have hcM : c ∉ Gal (K ⊔ cyc N) := fM.1.cx c hc
  have hcp : c ∈ Gal (kp (K ⊔ cyc N)) := hu.conj_mem hc
  have hm : s * c ∈ Gal (K ⊔ cyc N) := fM.1.two s hs c hcp hsM hcM
  have ci : c⁻¹ = c := hf.conj_inv hc
  have hy : c * g * c⁻¹ ∈ Gal (K ⊔ cyc N) := by
    have := hf.inv_conj_mem_gal_of_fd fM (inv_mem hcp) hg
    simpa using this
  have e1 : s * g * s⁻¹ = (s * c) * (c * g * c⁻¹) * (s * c)⁻¹ := by
    have : c * c = 1 := hf.conj_sq hc
    rw [ci]
    simp only [mul_inv_rev, ci, mul_assoc]
    rw [← mul_assoc c c, this, one_mul, ← mul_assoc c c, this, one_mul]
  have hgc : g ∈ Gal (cyc N) := Gal_sup_le_right hg
  have hgK : g ∈ Gal K := Gal_sup_le_left hg
  have tK : t ∈ K := (inf_le_left : kp K ≤ K) htK
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq t (zero_lt_one.trans hN)
  obtain ⟨k1, hz⟩ := kummerCocycle_conj_eq_inv (zero_lt_one.trans hN) hc (hf.mem_maximalRealSubfield_iff₂.1 htK).2 t0 hγ (mem_Gal.1 hgK t tK) hgc
  have hsK : s ∉ Gal K := fun h => hsM (key_fd par hN hK0 hs h)
  have hχ := hχd s (Gal_anti (hu.totally_real_subfield_mono le_sup_left) hs) hsK g hgK
  have h2 : 2 ≤ N := hN
  have d := J.dual N N a (zero_lt_one.trans hN) hlN h2 (fun i => a_ne par hb _) (a_sum par hN b) g hgc
  have cj := J.conj N N a (zero_lt_one.trans hN) hlN h2 (fun i => a_ne par hb _) (a_sum par hN b) c hc g hgc
  rw [cj] at d
  have hsθ : θ (s * g * s⁻¹) = θ (c * g * c⁻¹) := by rw [e1]; exact hom_conj hθh hm hy
  have f1 := hform γ hγ g hg
  have f2 := hform γ hγ _ hy
  rw [k1] at f2
  have z0 : jl (g γ / γ) ≠ 0 := by
    intro e0
    have := congrArg jl hz
    rw [map_pow, e0, zero_pow (zero_lt_one.trans hN).ne', map_one] at this
    exact zero_ne_one this
  have hnN : n + 1 ≤ N := n_lt par
  have odd : Odd n := par.np.odd_of_ne_two par.n2
  have e2 : (2 * hf n : ℤ) = ((n - 1 : ℕ) : ℤ) := by
    obtain ⟨k, rfl⟩ := odd
    simp [hf]
  rw [e2, zpow_natCast, hsθ]
  have n0 := par.np.pos
  have e3 : N - 2 = (n - 1) + (N - n - 1) := by omega
  rw [e3, pow_add] at d
  have hk : (jl (g γ / γ)) ^ e.val * (jl (g γ / γ)⁻¹) ^ e.val = 1 := by
    rw [map_inv₀, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ z0)]
  simp only [Units.val_mul, MulMemClass.coe_mul] at *
  rw [f1, f2]
  generalize ((J.th N N a g : Ol l) : Ql l) = T at d ⊢
  generalize ((J.th N N a (c * g * c⁻¹) : Ol l) : Ql l) = T' at d ⊢
  generalize jl (g γ / γ) ^ e.val = A at hk ⊢
  generalize jl (g γ / γ)⁻¹ ^ e.val = B at hk ⊢
  generalize ((χ g : Ol l) : Ql l) = X at hχ ⊢
  generalize ((χ (s * g * s⁻¹) : Ol l) : Ql l) = Y at hχ ⊢
  generalize eps l g ^ (n - 1) = E1 at d ⊢
  generalize eps l g ^ (N - n - 1) = E2 at d hχ
  linear_combination (E1 * T * T' * A * B) * hχ + (E1 * T * T' * E2) * hk + d


end DworkFamily.F.RootOfUnityExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.RootOfUnityExponent
open PolarisedDeformation DworkFamily DworkFamily.CyclotomicCyclicStep
variable {l N n u e : ℕ} [Fact l.Prime] {K : Fld}

lemma pow_gen {M : Type} [Monoid M] {x : M} {n i : ℕ} (hn : n.Prime) (h5 : x ^ n = 1) (a1 : x ^ i ≠ 1) :
    ∃ k, (x ^ i) ^ k = x := by
  have c : Nat.Coprime i n := ((Nat.Prime.coprime_iff_not_dvd hn).2 fun ⟨m, hm⟩ =>
    a1 (by rw [hm, pow_mul, h5, one_pow])).symm
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime c hn.one_lt
  exact ⟨m, by rw [← pow_mul, pow_eq_pow_mod _ h5, hm.2, pow_one]⟩

lemma actsOnRootsOfUnityByPow_pow {g : G} {a : ZMod N} (hN : 1 < N) (hg : ActsOnRootsOfUnityByPow N g a) (k : ℕ) : ActsOnRootsOfUnityByPow N (g ^ k) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact actsByPow_one_of_mem_gal_cyclotomic hN (one_mem _)
  | succ k ih => rw [pow_succ, pow_succ]; exact actsOnRootsOfUnityByPow_mul₂ (zero_lt_one.trans hN) ih hg

lemma inertia_le_gal_cyclotomic {P : Ideal Zb} (hP : P.IsMaximal) (hN : 1 < N) (hNP : (N : Zb) ∉ P) : Ine P ≤ Gal (cyc N) :=
  fun g hg => mem_Gal_cyc.2 fun z hz => by
    have := hP.isPrime
    let y : Zb := ⟨z, IsIntegral.of_pow (zero_lt_one.trans hN) (hz ▸ isIntegral_one)⟩
    exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) hNP (NumberField.RingOfIntegers.ext hz) hg)

variable {M : Fld} {σ : Fin n → G} {ϕ : G → (Ol l)ˣ} {W₁ R : Rep n (Ol l)}

lemma ex_sig (par : Par N n u) (hK0 : K0 N n u ≤ K) {g₀ : G} (h₀ : g₀ ∈ Gal K) (hne : g₀ ∉ Gal (K ⊔ cyc N)) :
    ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) := by
  have hN := one_lt par
  have : NeZero n := ⟨par.np.ne_zero⟩
  obtain ⟨i₀, hi₀⟩ := ex_i par hK0 h₀
  have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
  set a : ZMod N := (u : ZMod N) ^ i₀.val with ha
  have a1 : a ≠ 1 := fun e => hne (mem_Gal_sup.2 ⟨h₀, mem_gal_cyclotomic_of_actsByPow_one hN (e ▸ hi₀)⟩)
  obtain ⟨k, hk⟩ := pow_gen par.np h5 a1
  refine ⟨fun i => g₀ ^ (k * i.val), fun i => ⟨pow_mem h₀ _, ?_⟩⟩
  have e1 : a ^ (k * i.val) = (u : ZMod N) ^ i.val := by rw [pow_mul a, hk]
  rw [← e1]
  exact actsOnRootsOfUnityByPow_pow hN hi₀ _

lemma frob_ne (par : Par N n u) (he : e.Prime) (heN : e ∣ N) {P : Ideal Zb} [P.IsPrime] (heP : (e : Zb) ∉ P) {φ : G}
    (hφ : IsFrob K P φ) (hord : orderOf (GaloisComparison.qq K P : ZMod e) = n) : φ ∉ Gal (K ⊔ cyc N) := fun h => by
  have h1 : ActsOnRootsOfUnityByPow e φ (GaloisComparison.qq K P : ZMod e) := FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast rfl fun z hz => FrobeniusMonomialShape.frob_root heP hφ hz
  have h2 : φ ∈ Gal (cyc e) := mem_Gal_cyc.2 fun z hz => by
    obtain ⟨m, rfl⟩ := heN
    exact mem_Gal_cyc.1 (Gal_sup_le_right h) z (by rw [pow_mul, hz, one_pow])
  have h3 := actsOnRootsOfUnityByPow_unique_of_one_lt he.one_lt h1 (actsByPow_one_of_mem_gal_cyclotomic he.one_lt h2)
  rw [h3, orderOf_one] at hord
  exact par.np.one_lt.ne hord

lemma hom_pow {H : Subgroup G} {A : Type} [Monoid A] {θ : G → A} (hθ : IsHom H θ) {x : G} (hx : x ∈ H) (k : ℕ) :
    θ (x ^ (k + 1)) = θ x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, hθ _ (pow_mem hx _) _ hx, ih, ← pow_succ]

variable {σ : Fin n → G} {ϕ : G → (Ol l)ˣ} {W₁ R : Rep n (Ol l)}

lemma nat_notin {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (hlN : ¬ l ∣ N) : (N : Zb) ∉ P := fun h => by
  have c : IsCoprime (l : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hlN)
  obtain ⟨a, b, e⟩ := c.map (Int.castRingHom Zb)
  simp only [eq_intCast, Int.cast_natCast] at e
  exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (e ▸ P.add_mem (P.mul_mem_left _ hl) (P.mul_mem_left _ h)))

end DworkFamily.F.RootOfUnityExponent
end
end
