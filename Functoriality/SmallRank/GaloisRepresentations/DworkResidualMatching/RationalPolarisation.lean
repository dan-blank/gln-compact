import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Main
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalTransvections
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.AdjointRationalConjugacy
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.OpenSubgroups
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.ActionOnConstants
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DecompositionAndGeometricGroups
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
namespace B
open DworkFamily.C.ProjectiveNormaliserDeterminant
section
variable {n : ℕ} {K : Type} [Field K]
def InverseTransposeHom₅ (n : ℕ) (K : Type) [Field K] : GL (Fin n) K →* GL (Fin n) K := MonoidHom.mk' C.InnerOuterScalars.T C.InnerOuterScalars.T_mul

theorem TH_val (g : GL (Fin n) K) : (InverseTransposeHom₅ n K g).val = (g⁻¹).valᵀ := rfl

end
end B

end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R.E
open PolarisedDeformation PolarisedDeformation.hf

section lin
variable {n : ℕ} {K : Type} [Field K]

lemma scal_unique (hn : 0 < n) (T : GL (Fin n) K) (e e' : Kˣ)
    (h : (e : K) • T.val = (e' : K) • T.val) : e = e' := by
  have h1 : (e : K) • (1 : Matrix (Fin n) (Fin n) K) = (e' : K) • 1 := by
    have := congrArg (· * T⁻¹.val) h
    simpa [smul_mul_assoc, mul_assoc] using this
  have h2 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  exact Units.ext (by simpa using h2)

lemma inv_val_of_smul (A T : GL (Fin n) K) (e : Kˣ) (h : A.val = (e : K) • T.val) :
    A⁻¹.val = ((e⁻¹ : Kˣ) : K) • T⁻¹.val := by
  have h1 : A.val * (((e⁻¹ : Kˣ) : K) • T⁻¹.val) = 1 := by
    rw [h, smul_mul_smul_comm]; simp
  calc A⁻¹.val = A⁻¹.val * (A.val * (((e⁻¹ : Kˣ) : K) • T⁻¹.val)) := by rw [h1, mul_one]
    _ = ((e⁻¹ : Kˣ) : K) • T⁻¹.val := by rw [← mul_assoc]; simp

lemma scalars_mul_eq_one_of_polarisation (hn : 0 < n) (r r' t t' J J' : GL (Fin n) K) (η η' la e : Kˣ)
    (hA : r'.val = (la : K) • (J.val * r⁻¹.valᵀ * J⁻¹.val))
    (hB : t'.val = (la : K) • (J'.val * t⁻¹.valᵀ * J'⁻¹.val))
    (hJ : J.val = (e : K) • J'.val) (h1 : r.val = (η : K) • t.val) (h2 : r'.val = (η' : K) • t'.val) :
    η' * η = 1 := by
  have h3 : r'.val = ((η⁻¹ : Kˣ) : K) • t'.val := by
    rw [hA, hB, inv_val_of_smul _ _ _ hJ, inv_val_of_smul _ _ _ h1, hJ, Matrix.transpose_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    have : (e : K) * ((e⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination ((η⁻¹ : Kˣ) : K) * (la : K) * this
  have h4 : η' = η⁻¹ := scal_unique hn t' _ _ (h2.symm.trans h3)
  rw [h4]; simp

lemma tw_val {A : Type} [CommRing A] (T : Rep n A) (η : G → Aˣ) (g : G) :
    (TensorProductLifting.tw T η g).val = (η g : A) • (T g).val := by
  show Matrix.diagonal (fun _ => (η g : A)) * (T g).val = _
  rw [← Matrix.smul_one_eq_diagonal, smul_mul_assoc, one_mul]

end lin

section st
variable {F : Fld} {a : Qb} (pl : MoretBaillyTheory.PlaceOverPoint₂ a)

lemma st_mul {g h : FunctionFieldGaloisGroup F} (hg : MemPlaceDecompositionGroup pl g) (hh : MemPlaceDecompositionGroup pl h) : MemPlaceDecompositionGroup pl (g * h) := fun z =>
  (hg (h.1 z)).trans (hh z)

lemma st_inv {g : FunctionFieldGaloisGroup F} (hg : MemPlaceDecompositionGroup pl g) : MemPlaceDecompositionGroup pl g⁻¹ := fun z => by
  have := hg (g⁻¹.1 z)
  have e : g.1 (g⁻¹.1 z) = z := by
    show (g * g⁻¹).1 z = z
    simp
  rw [e] at this
  exact this.symm
end st

lemma conj_mem {L : Fld} (h : CM (kp L) L) {x g : G} (hx : x ∈ Gal (kp L)) (hg : g ∈ Gal L) :
    x * g * x⁻¹ ∈ Gal L := by
  have hle : Gal L ≤ Gal (kp L) := Gal_anti h.le
  by_cases hxL : x ∈ Gal L
  · exact (Gal L).mul_mem ((Gal L).mul_mem hxL hg) ((Gal L).inv_mem hxL)
  · have h1 : x * g ∉ Gal L := fun h' => hxL (by simpa using (Gal L).mul_mem h' ((Gal L).inv_mem hg))
    have h2 : x⁻¹ ∉ Gal L := fun h' => hxL (by simpa using (Gal L).inv_mem h')
    exact h.two _ ((Gal (kp L)).mul_mem hx (hle hg)) _ ((Gal (kp L)).inv_mem hx) h1 h2

end DworkFamily.R.E
namespace DworkFamily.R
open PolarisedDeformation PolarisedDeformation.hf DworkFamily.R.E

theorem out : DworkFamily.R.ResidualMatchingConclusion := by
  intro N n q _ L M S c a R om A B T pb hn hCM hLM hM ha hac hA hB hAd
  have fdM : FiniteDimensional ℚ M := hM.1
  have fdL : FiniteDimensional ℚ L := hCM.fd
  have fdk : FiniteDimensional ℚ (M ⊔ L : Fld) := inferInstance
  have hak : a ∈ (M ⊔ L : Fld) := (le_sup_left : M ≤ M ⊔ L) ha
  obtain ⟨hhom, hsm, X, hX⟩ := hA.spc a pb (M ⊔ L) hac fdk le_sup_right hak
  have hGk : ∀ τ, τ ∈ Gal (M ⊔ L) ↔ τ ∈ Gal M ∧ τ ∈ Gal L := fun τ => by rw [Gal_sup]; rfl
  have hGM : Gal M ≤ Gal (kp L) := Gal_anti hLM
  have lift : ∀ τ ∈ Gal M, ∃ h, MemPlaceDecompositionGroup pb h ∧ S.σ h = τ := fun τ h =>
    S.lift a pb τ (hGM h) (mem_Gal.1 h a ha)
  have ex : ∀ τ ∈ Gal (M ⊔ L), ∃ e : (kl q)ˣ,
      (X * red (R c a) τ * X⁻¹).val = (e : kl q) • (T τ).val := by
    intro τ hτ
    obtain ⟨hτM, hτL⟩ := (hGk _).1 hτ
    obtain ⟨g, hg, rfl⟩ := lift τ hτM
    have h2 : C.inn (A.ρ g).val = C.inn (B.ρ g).val := by
      rw [← A.adi g hτL, ← B.adi g hτL, hAd g hg hτM]
    obtain ⟨e, he⟩ := (C.scale₃ n _ (A.ρ g) (B.ρ g) (A.ρ g) (B.ρ g) hn).1 h2
    exact ⟨e, by rw [← hX g hg hτ, he, hB.hρ g hτL]⟩
  let η : G → (kl q)ˣ := fun τ => if h : τ ∈ Gal (M ⊔ L) then (ex τ h).choose else 1
  have hη : ∀ τ ∈ Gal (M ⊔ L), (X * red (R c a) τ * X⁻¹).val = (η τ : kl q) • (T τ).val := by
    intro τ h
    simp only [η, dif_pos h]
    exact (ex τ h).choose_spec
  have h3 : ∀ g, MemPlaceDecompositionGroup pb g → S.σ g ∈ Gal (M ⊔ L) →
      (A.ρ g).val = (η (S.σ g) : kl q) • (T (S.σ g)).val := fun g hg hk => by
    rw [hX g hg hk]; exact hη _ hk
  refine ⟨η, ⟨?_, ?_, ?_⟩, ⟨X⁻¹, ?_⟩, h3⟩
  · intro τ hτ τ' hτ'
    have hL := ((hGk _).1 hτ).2
    have hL' := ((hGk _).1 hτ').2
    refine scal_unique hn (T (τ * τ')) _ _ ?_
    rw [← hη _ ((Gal _).mul_mem hτ hτ'), hhom τ hτ τ' hτ', hB.hom τ hL τ' hL']
    have : X * (red (R c a) τ * red (R c a) τ') * X⁻¹ =
        (X * red (R c a) τ * X⁻¹) * (X * red (R c a) τ' * X⁻¹) := by group
    rw [this, Units.val_mul, hη _ hτ, hη _ hτ', Units.val_mul, Units.val_mul, smul_mul_smul_comm]
  · obtain ⟨N1, f1, h1⟩ := hB.sm
    obtain ⟨N2, f2, h2⟩ := hsm
    refine ⟨N1 ⊔ N2, inferInstance, fun g hg hN => ?_⟩
    rw [Gal_sup] at hN
    have e1 := h1 g ((hGk _).1 hg).2 hN.1
    have e2 := h2 g hg hN.2
    refine scal_unique hn (T g) _ _ ?_
    rw [← hη _ hg, e1, e2]; simp
  · intro s hs hns g hg
    have hsM : s ∈ Gal M := Gal_anti (totallyReal_le_maximalRealSubfield hM le_sup_left) hs
    have hsL : s ∉ Gal L := fun h => hns ((hGk s).2 ⟨hsM, h⟩)
    obtain ⟨hgM, hgL⟩ := (hGk _).1 hg
    obtain ⟨s', hs', rfl⟩ := lift s hsM
    obtain ⟨g', hg', rfl⟩ := lift g hgM
    have hc : S.σ (s' * g' * s'⁻¹) = S.σ s' * S.σ g' * (S.σ s')⁻¹ := by simp
    have hcM : S.σ (s' * g' * s'⁻¹) ∈ Gal M := by
      rw [hc]; exact (Gal M).mul_mem ((Gal M).mul_mem hsM hgM) ((Gal M).inv_mem hsM)
    have hcL : S.σ (s' * g' * s'⁻¹) ∈ Gal L := by
      rw [hc]; exact conj_mem hCM (hGM hsM) hgL
    have hck := (hGk _).2 ⟨hcM, hcL⟩
    have hst := st_mul pb (st_mul pb hs' hg') (st_inv pb hs')
    have h2 : C.out (A.J s').val = C.out (B.J s').val := by
      rw [← A.adjoint_eq_outer s' hsL, ← B.adjoint_eq_outer s' hsL, hAd s' hs' hsM]
    obtain ⟨e, he⟩ := (C.scale₃ n _ (A.ρ g') (A.ρ g') (A.J s') (B.J s') hn).2.1 h2
    have hpa := A.pol s' g' hsL hgL
    have hpb := B.pol s' g' hsL hgL
    rw [hA.lamD a pb hac g' hg' hgL] at hpa
    rw [hB.hl g' hgL, hB.hρ _ hcL, hB.hρ _ hgL] at hpb
    rw [← hc]
    exact scalars_mul_eq_one_of_polarisation hn _ _ _ _ _ _ _ _ _ _ hpa hpb he (h3 g' hg' hg) (h3 _ hst hck)
  · intro h hh
    have : TensorProductLifting.tw T η h = X * red (R c a) h * X⁻¹ :=
      Units.ext (by rw [tw_val]; exact (hη h hh).symm)
    rw [this]; group

end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace M
variable {n : ℕ} {K : Type} [Field K]

def tp (W : GL (Fin n) K) : GL (Fin n) K where
  val := (W⁻¹).valᵀ
  inv := W.valᵀ
  val_inv := by rw [← Matrix.transpose_mul, W.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, W.inv_mul, Matrix.transpose_one]

theorem invTranspose_mul₂ (A B : GL (Fin n) K) : tp (A * B) = tp A * tp B := by
  apply Units.ext
  show ((A * B)⁻¹).valᵀ = (A⁻¹).valᵀ * (B⁻¹).valᵀ
  rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem invTranspose_inv₂ (A : GL (Fin n) K) : tp A⁻¹ = (tp A)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← invTranspose_mul₂, inv_mul_cancel]
  apply Units.ext
  show ((1 : GL (Fin n) K)⁻¹).valᵀ = 1
  simp

theorem scal_one (hn : 0 < n) (X : GL (Fin n) K) (e : Kˣ) (h : X.val = (e : K) • X.val) : e = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : (1 : Matrix (Fin n) (Fin n) K) = (e : K) • 1 := by
    have := congrArg (· * (X⁻¹).val) h
    simpa [Matrix.smul_mul, X.mul_inv] using this
  have h2 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  simp at h2
  exact Units.ext h2.symm

theorem scal_conj (hn : 0 < n) (X T R : GL (Fin n) K) (e : Kˣ) (m : ℕ) (hR : R = X * T * X⁻¹)
    (he : R.val = (e : K) • T.val) (hm : Nat.Coprime m n) (hT : T ^ m = 1) : e = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd : Matrix.GeneralLinearGroup.det R = Matrix.GeneralLinearGroup.det T := by
    rw [hR, map_mul, map_mul, map_inv, mul_comm (Matrix.GeneralLinearGroup.det X), mul_assoc, mul_inv_cancel, mul_one]
  have hdv : R.val.det = T.val.det := congrArg Units.val hd
  have h1 : e ^ n = 1 := by
    rw [he, Matrix.det_smul, Fintype.card_fin] at hdv
    have hT0 : T.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det T).ne_zero
    exact Units.ext (by simpa using mul_right_cancel₀ hT0 (hdv.trans (one_mul _).symm))
  have hRm : R ^ m = 1 := by rw [hR, conj_pow, hT, mul_one, mul_inv_cancel]
  have h2 : e ^ m = 1 := by
    have hv : (R ^ m).val = ((e : K) ^ m) • (T ^ m).val := by
      rw [Units.val_pow_eq_pow_val, he, _root_.smul_pow, Units.val_pow_eq_pow_val]
    rw [hRm, hT, Units.val_one] at hv
    have h3 := congrFun (congrFun hv ⟨0, hn⟩) ⟨0, hn⟩
    simp at h3
    exact Units.ext (by simpa using h3.symm)
  have : e ^ m.gcd n = 1 := pow_gcd_eq_one.2 ⟨h2, h1⟩
  rwa [hm.gcd_eq_one, pow_one] at this

theorem pol_conj (JA JB W Tm R R' : GL (Fin n) K) (a : K)
    (hA : R.val = a • (JA.val * ((W * Tm * W⁻¹)⁻¹).valᵀ * (JA⁻¹).val))
    (hB : R'.val = a • (JB.val * (Tm⁻¹).valᵀ * (JB⁻¹).val)) :
    R = (JA * tp W * JB⁻¹) * R' * (JA * tp W * JB⁻¹)⁻¹ := by
  apply Units.ext
  have e1 : ((W * Tm * W⁻¹)⁻¹).valᵀ = (tp (W * Tm * W⁻¹)).val := rfl
  have e2 : (Tm⁻¹).valᵀ = (tp Tm).val := rfl
  rw [e1, invTranspose_mul₂, invTranspose_mul₂, invTranspose_inv₂] at hA
  rw [e2] at hB
  rw [Units.val_mul (JA * tp W * JB⁻¹ * R'), Units.val_mul _ R', hB, Matrix.mul_smul, Matrix.smul_mul, hA]
  congr 1
  simp only [← Units.val_mul]
  congr 1
  group

section
variable {L : Fld} {S : Sg (kp L)} {K : Type} [Field K]

theorem conj_mem_gal_of_cm₄ (hc : CM (kp L) L) {s g : G} (hs : s ∈ Gal (kp L)) (hg : g ∈ Gal L) : s * g * s⁻¹ ∈ Gal L := by
  have hle : Gal L ≤ Gal (kp L) := IntermediateField.fixingSubgroup_antitone hc.le
  by_cases h : s ∈ Gal L
  · exact (Gal L).mul_mem ((Gal L).mul_mem h hg) ((Gal L).inv_mem h)
  · refine hc.two _ ((Gal (kp L)).mul_mem hs (hle hg)) _ ((Gal (kp L)).inv_mem hs) ?_ (fun h' => h ?_)
    · exact fun h' => h (by simpa using (Gal L).mul_mem h' ((Gal L).inv_mem hg))
    · simpa using (Gal L).inv_mem h'

theorem rho_one (A : PolarisedRepWithAdjoint S L n K) : A.ρ 1 = 1 := by
  have h1 : S.σ 1 ∈ Gal L := by simp [(Gal L).one_mem]
  have := A.mul 1 1 h1 h1
  rw [mul_one] at this
  exact (left_eq_mul.mp this)

theorem rho_inv (A : PolarisedRepWithAdjoint S L n K) {a : FunctionFieldGaloisGroup (kp L)} (h : S.σ a ∈ Gal L) : A.ρ a⁻¹ = (A.ρ a)⁻¹ := by
  have h' : S.σ a⁻¹ ∈ Gal L := by simpa using (Gal L).inv_mem h
  have := A.mul a a⁻¹ h h'
  rw [mul_inv_cancel, rho_one] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem rho_conj (A : PolarisedRepWithAdjoint S L n K) {s g : FunctionFieldGaloisGroup (kp L)} (hs : S.σ s ∈ Gal L) (hg : S.σ g ∈ Gal L) :
    A.ρ (s * g * s⁻¹) = A.ρ s * A.ρ g * (A.ρ s)⁻¹ := by
  have h' : S.σ s⁻¹ ∈ Gal L := by simpa using (Gal L).inv_mem hs
  have h2 : S.σ (s * g) ∈ Gal L := by simpa using (Gal L).mul_mem hs hg
  rw [A.mul _ _ h2 h', A.mul _ _ hs hg, rho_inv A hs]

theorem rho_eq (hc : CM (kp L) L) (A : PolarisedRepWithAdjoint S L n K) (Kk : Subgroup (FunctionFieldGaloisGroup (kp L))) {w g g₂ : FunctionFieldGaloisGroup (kp L)}
    (hK : ∀ h ∈ Kk, S.σ h ∈ Gal L ∧ A.ρ h = 1) (h2 : S.σ g₂ ∈ Gal L)
    (hg : S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹) (hk : g⁻¹ * (w * g₂ * w⁻¹) ∈ Kk) :
    S.σ g ∈ Gal L ∧ A.ρ g = A.ρ (w * g₂ * w⁻¹) := by
  have hgL : S.σ g ∈ Gal L := hg ▸ conj_mem_gal_of_cm₄ hc (S.mem w) h2
  refine ⟨hgL, ?_⟩
  obtain ⟨k1, k2⟩ := hK _ hk
  have := A.mul g _ hgL k1
  rw [k2, mul_one, mul_inv_cancel_left] at this
  exact this.symm

theorem st_mul {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {g h : FunctionFieldGaloisGroup (kp L)} (hg : MemPlaceDecompositionGroup pl g) (hh : MemPlaceDecompositionGroup pl h) : MemPlaceDecompositionGroup pl (g * h) :=
  fun z => (hg (h.1 z)).trans (hh z)

theorem st_inv {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {g : FunctionFieldGaloisGroup (kp L)} (hg : MemPlaceDecompositionGroup pl g) : MemPlaceDecompositionGroup pl g⁻¹ := fun z => by
  have := hg (g⁻¹.1 z)
  have e : g.1 (g⁻¹.1 z) = z := by
    have : (g * g⁻¹).1 z = z := by rw [mul_inv_cancel]; rfl
    exact this
  rw [e] at this
  exact this.symm
end
end M
open _root_.DworkFamily.R.M

theorem trl_holds : TwistingCharacterTrivial := by
  intro n q _ L S A T p0 Kk w w0 g g₂ e hn hc hT hK s0 hw hAd s2 h2 hg hk he
  obtain ⟨hgL, hρ⟩ := rho_eq hc A Kk hK h2 hg hk
  obtain ⟨ε, hε⟩ : ∃ ε, ε = w0⁻¹ * w := ⟨_, rfl⟩
  have hσε : S.σ ε = 1 := by rw [hε, map_mul, map_inv, hw, inv_mul_cancel]
  have hεL : S.σ ε ∈ Gal L := by rw [hσε]; exact (Gal L).one_mem
  have hAdε : A.Ad ε = 1 := by rw [hε, map_mul, map_inv, hAd, inv_mul_cancel]
  have hinn : C.inn (A.ρ ε).val (A.ρ g₂).val = (A.ρ g₂).val := by
    rw [← A.adi ε hεL, hAdε]; rfl
  obtain ⟨g₃, h₃⟩ : ∃ g₃, g₃ = ε * g₂ * ε⁻¹ := ⟨_, rfl⟩
  have h3 : A.ρ g₃ = A.ρ g₂ := by
    apply Units.ext
    rw [h₃, rho_conj A hεL h2, Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
    exact hinn
  have hl3 : A.lam g₃ = A.lam g₂ := by rw [h₃]; exact A.lcj ε g₂ h2
  have hσ3 : S.σ g₃ ∈ Gal L := by
    rw [h₃, map_mul, map_mul, map_inv, hσε]; simpa using h2
  have hw' : w * g₂ * w⁻¹ = w0 * g₃ * w0⁻¹ := by rw [h₃, hε]; group
  have hσ0 : S.σ (w0 * g₂ * w0⁻¹) = S.σ g := by
    rw [hg, map_mul, map_mul, map_inv, hw]
  have hT0 : A.ρ (w0 * g₂ * w0⁻¹) = T (S.σ g) := by
    rw [← hσ0]
    exact hT _ (st_mul (st_mul s0 s2) (st_inv s0)) (hσ0 ▸ hgL)
  have h4 : A.ρ (w0 * g₃ * w0⁻¹) = A.ρ (w0 * g₂ * w0⁻¹) := by
    by_cases h : S.σ w0 ∈ Gal L
    · rw [rho_conj A h hσ3, rho_conj A h h2, h3]
    · apply Units.ext
      rw [A.pol _ _ h hσ3, A.pol _ _ h h2, h3, hl3]
  have h5 : A.ρ g = T (S.σ g) := by rw [hρ, hw', h4, hT0]
  rw [h5] at he
  exact scal_one hn _ e he

theorem unr : TwistCharacterUnramified := by
  intro n q _ L S A B T om Kk w g g₂ e W m hn hc hB hK h2 hW hl hg hk he hm hTm
  obtain ⟨hgL, hρ⟩ := rho_eq hc A Kk hK h2 hg hk
  have hσ : S.σ (w * g₂ * w⁻¹) = S.σ g := by rw [hg, map_mul, map_mul, map_inv]
  have hTg : B.ρ (w * g₂ * w⁻¹) = T (S.σ g) := by
    rw [← hσ]; exact hB.hρ _ (hσ ▸ hgL)
  have h2T : B.ρ g₂ = T (S.σ g₂) := hB.hρ _ h2
  obtain ⟨X, hX⟩ : ∃ X, A.ρ g = X * T (S.σ g) * X⁻¹ := by
    by_cases h : S.σ w ∈ Gal L
    · refine ⟨A.ρ w * W * (B.ρ w)⁻¹, ?_⟩
      rw [hρ, rho_conj A h h2, hW, ← hTg, rho_conj B h h2, h2T]
      group
    · refine ⟨_, hρ.trans (pol_conj (A.J w) (B.J w) W (T (S.σ g₂)) _ (T (S.σ g)) (om (S.σ g₂) : kl q) ?_ ?_)⟩
      · rw [A.pol _ _ h h2, hW, hl]
      · rw [← hTg, B.pol _ _ h h2, h2T, hB.hl _ h2]
  exact scal_conj hn X (T (S.σ g)) (A.ρ g) e m hX he hm hTm
end DworkFamily.R
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
open scoped Pointwise Classical
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation

theorem exists_place_representatives_division : PlaceRepresentativesExist := by
  intro p l L D hl hF hD
  obtain ⟨B, hB⟩ := hD.fin
  obtain ⟨T, t1, t2, t3⟩ := AutomorphyLiftingStatement.reps hF (fun P => P.IsMaximal ∧ (P ∈ D ∨ (l : Zb) ∈ P)) (insert l B) (by
    rintro P ⟨hP, h⟩
    refine ⟨hP, fun o => ?_⟩
    rcases h with h | h
    · exact hB P h fun q hq pq => o q (Finset.mem_insert_of_mem hq) pq
    · exact o l (Finset.mem_insert_self _ _) hl h)
  refine ⟨T, t1, t2, fun P' hP' h => ?_⟩
  obtain ⟨P, hP, s, hs, e⟩ := t3 P' ⟨hP', h⟩
  exact ⟨P, hP, s, hs, e⟩

theorem good : GoodParameterAtPrime := by
  intro N P s a c hN hP h ⟨c0, ci, cv⟩
  obtain ⟨O, hO⟩ := EllipticTateModule.GoodReductionValuationRing.exO hP
  have hO2 := MoretBaillyTheory.AbsoluteGaloisTransfer.centre_comap_smul hO s
  have hm : (s • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
  have key : ∀ x : Qb, IntAt (s • P) x ↔ O.valuation (s⁻¹ x) ≤ 1 := fun x => by
    unfold IntAt
    rw [← EllipticTateModule.GoodReductionValuationRing.frac hm hO2]
    exact (O.valuation_le_one_iff _).symm
  have ha : O.valuation (s⁻¹ a) < 1 := h O hO
  have c1 : O.valuation (s⁻¹ c) ≤ 1 := (key c).1 ci
  have c2 : (O.valuation (s⁻¹ c))⁻¹ ≤ 1 := by
    have := (key c⁻¹).1 cv
    rwa [map_inv₀, map_inv₀] at this
  have c3 : O.valuation (s⁻¹ c) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (s⁻¹ : G).injective]
    exact c0
  have c4 : O.valuation (s⁻¹ c) = 1 := le_antisymm c1 (by
    have := mul_le_mul_right c2 (O.valuation (s⁻¹ c))
    rwa [mul_inv_cancel₀ c3, mul_one] at this)
  have hp : O.valuation (s⁻¹ (a ^ N)) < 1 := by
    rw [map_pow, map_pow]
    exact pow_lt_one₀ zero_le ha hN.ne'
  have e : O.valuation (s⁻¹ (a ^ N - c)) = 1 := by
    have hp' : O.valuation (s⁻¹ (a ^ N)) < O.valuation (s⁻¹ c) := by rwa [c4]
    rw [map_sub, Valuation.map_sub_eq_of_lt_right _ hp', c4]
  refine ⟨(key a).2 ha.le, ?_, (key _).2 e.le, (key _).2 ?_⟩
  · intro z
    rw [z, map_zero, map_zero] at e
    exact zero_ne_one e
  · rw [map_inv₀, map_inv₀, e, inv_one]

end DworkFamily.R
end
end
