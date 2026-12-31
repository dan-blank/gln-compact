import Functoriality.SmallRank.AutomorphicForms.GenericTransfer.BorelFunctionals
import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.WhittakerFunctional
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
abbrev GG (v : Pl F) (n : ℕ) := Sp (1 + n) (Fv F v)
def em : SymplecticIndex₂ n → SymplecticIndex₂ (1 + n) := Sum.map (Fin.natAdd 1) (Fin.natAdd 1)
def eq (n : ℕ) : SymplecticIndex₂ 1 ⊕ SymplecticIndex₂ n ≃ SymplecticIndex₂ (1 + n) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
theorem eq_em (c) : eq n (.inr c) = em c := by cases c <;> rfl
theorem em_inj {c d : SymplecticIndex₂ n} : em c = em d ↔ c = d := by rw [← eq_em, ← eq_em, (eq n).apply_eq_iff_eq, Sum.inr.injEq]
def bm {k : Type} [Field k] (A : Matrix (SymplecticIndex₂ 1) (SymplecticIndex₂ 1) k) (h : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) k) : Matrix (SymplecticIndex₂ (1 + n)) (SymplecticIndex₂ (1 + n)) k :=
  reindex (eq n) (eq n) (fromBlocks A 0 0 h)
section
variable {k : Type} [Field k] {A A' : Matrix (SymplecticIndex₂ 1) (SymplecticIndex₂ 1) k} {h h' : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) k}
theorem bm_apply_eq_fromBlocks₂ (x y) : bm A h (eq n x) (eq n y) = fromBlocks A 0 0 h x y := by simp [bm]
theorem blockMatrix_mul₅ : bm A h * bm A' h' = bm (A * A') (h * h') := by
  simp [bm, submatrix_mul_equiv, fromBlocks_multiply]
theorem bm_transpose : (bm A h)ᵀ = bm Aᵀ hᵀ := by simp [bm, fromBlocks_transpose]
theorem J_eq_bm_J_J : Matrix.J (Fin (1 + n)) k = bm (Matrix.J _ k) (Matrix.J _ k) := Matrix.ext fun i j => by
  obtain ⟨i, rfl⟩ := (eq n).surjective i; obtain ⟨j, rfl⟩ := (eq n).surjective j
  rw [bm_apply_eq_fromBlocks₂]
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [eq, Matrix.J, one_apply, Fin.ext_iff] <;> omega
theorem blockMatrix_one₄ : bm (1 : Matrix (SymplecticIndex₂ 1) (SymplecticIndex₂ 1) k) (1 : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) k) = 1 := by simp [bm]
end
def blk : Sp 1 (Fv F v) × Sp n (Fv F v) →* GG v n where
  toFun p := ⟨bm p.1.val p.2.val, by
    rw [SymplecticGroup.mem_iff, J_eq_bm_J_J, bm_transpose, blockMatrix_mul₅, blockMatrix_mul₅, SymplecticGroup.mem_iff.1 p.1.2, SymplecticGroup.mem_iff.1 p.2.2]⟩
  map_one' := Subtype.ext blockMatrix_one₄
  map_mul' _ _ := Subtype.ext blockMatrix_mul₅.symm
def io : Sp n (Fv F v) →* GG v n := blk.comp (MonoidHom.inr _ _)
def d1 : (Fv F v)ˣ →* Sp 1 (Fv F v) := MonoidHom.mk' (fun a => mS (dg fun _ => a)) fun a b => by
  rw [← siegelLevi_mul]; congr 1; exact Units.ext (by simp [dg])
def DD : (Fv F v)ˣ →* GG v n := blk.comp ((MonoidHom.inl _ _).comp d1)
variable {g k l u : GG v n} {h : Sp n (Fv F v)} {a : (Fv F v)ˣ}
theorem em_ne {a b : SymplecticIndex₂ n} (e : a ≠ b) : em a ≠ em b := em_inj.not.2 e
end LocalCoefficients.SymplecticLocalCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n]
variable {g k p u : GG v n} {z : ℤ} {μ : Fin (1 + n) → ℤ} {ψ : AddChar (Fv F v) Circle}
  {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {W : Sp n (Fv F v) → ℂ} {κ : (Fv F v)ˣ →* ℂˣ}
def SU (κ : (Fv F v)ˣ →* ℂˣ) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) : Submodule ℂ (GG v n → ℂ) where
  carrier := {f | FSmooth f ∧ (∀ u ∈ MaximalParabolicRadical₂ v 1 n, ∀ g, f (u * g) = f g) ∧ (∀ a g, f (DD a * g) = κ a * f g) ∧
    ∀ g, (fun h => f (io h * g)) ∈ 𝒲}
  zero_mem' := ⟨FSmooth.zero, fun _ _ _ => rfl, fun _ _ => (mul_zero _).symm, fun _ => 𝒲.zero_mem⟩
  add_mem' a b := ⟨a.1.add b.1, fun u h g => by simp [a.2.1 u h, b.2.1 u h], fun x g => by simp [a.2.2.1, b.2.2.1, mul_add],
    fun g => 𝒲.add_mem (a.2.2.2 g) (b.2.2.2 g)⟩
  smul_mem' c _ a := ⟨a.1.smul c, fun u h g => by simp [a.2.1 u h], fun x g => by simp [a.2.2.1, mul_left_comm],
    fun g => 𝒲.smul_mem c (a.2.2.2 g)⟩
theorem RInv_SU : IsRightInvariantSpace (SU κ 𝒲) := fun x f a => ⟨a.1.rt x, fun u h g => by simp only [rt, mul_assoc, a.2.1 u h],
  fun y g => by simp only [rt, mul_assoc, a.2.2.1], fun g => by simpa only [rt, mul_assoc] using a.2.2.2 (g * x)⟩
def πS (κ : (Fv F v)ˣ →* ℂˣ) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) : Representation ℂ (GG v n) (SU κ 𝒲) := RInv_SU.rep
structure Dat (ψ : AddChar (Fv F v) Circle) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) (W : Sp n (Fv F v) → ℂ) : Prop where
  odd : OddUnram v ψ
  wm : IsWhittakerModel₂ ψ 𝒲
  mem : W ∈ 𝒲
  sph : IsNormalizedSphericalSp W
def IsUnramifiedLocalCharacter₂ (κ : (Fv F v)ˣ →* ℂˣ) : Prop := ∀ a, ‖a.val‖ = 1 → κ a = 1
theorem Dat.one (D : Dat ψ 𝒲 W) {Y} (hY : Y ∈ 𝒲) (h : ∀ k ∈ Kv n v, rt k Y = Y) : Y = Y 1 • W := by_contra fun e =>
  sphOneSp v n ψ D.odd 𝒲 D.wm _ (sub_mem hY (𝒲.smul_mem _ D.mem)) (sub_ne_zero.2 e) (fun k hk => by
    funext x; simp only [rt, Pi.sub_apply, Pi.smul_apply]
    rw [show Y (x * k) = Y x from congrFun (h k hk) x, show W (x * k) = W x from congrFun (D.sph.2 k hk) x]) (by simp [D.sph.1])
variable {f : SU κ 𝒲} {hf : f ∈ fx (πS κ 𝒲) (Kv _ v)} {a b : SymplecticIndex₂ (1 + n)}
end LocalCoefficients.SymplecticLocalCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n]
section gen
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
  [FiniteDimensional ℂ (IwahoriFixedVectors π)] {a b : SymplecticIndex₂ n}
def act : LA n →ₐ[ℂ] Module.End ℂ (IwahoriFixedVectors π) := AddMonoidAlgebra.lift ℂ _ _ (exθ hs).choose
end gen
end LocalCoefficients.SymplecticLocalCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n]
variable {ψ : AddChar (Fv F v) Circle} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {W : Sp n (Fv F v) → ℂ}
  {κ : (Fv F v)ˣ →* ℂˣ} {t t' : Fin n → ℂˣ} {x : ℂˣ}
section abs
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG v n) V} {hs : Smooth π}
  [FiniteDimensional ℂ (IwahoriFixedVectors π)] {G : ℤ → IwahoriFixedVectors π}
structure Cuts (hs : Smooth π) (G : ℤ → IwahoriFixedVectors π) : Prop where
  one : G 1 = 0
  S : ∀ {a b z} (r : IsSimpleAffineRoot a b 0), z ≠ pp a → z ≠ pp b.swap → TT hs r.ne (G z) = qc v • G z
  T : ∀ {a b} (r : IsSimpleAffineRoot a b 0), TT hs r.ne (G (pp a)) = G (pp a + 1) - G (pp a) + qc v • G (pp a - 1)
  T' : ∀ {a b} (r : IsSimpleAffineRoot a b 0), TT hs r.ne (G (pp b.swap)) = G (pp b.swap + 1) - G (pp b.swap) + qc v • G (pp b.swap - 1)
  scal : ∀ {x}, (∀ (a b : SymplecticIndex₂ n) (r : IsSimpleAffineRoot a b 0), rA (em_ne r.ne) x = x) → ∃ c : ℂ, act hs x (G 0) = c • G 0
variable (C : Cuts hs G)
include C
end abs
variable [FiniteDimensional ℂ (IwahoriFixedVectors (πS κ 𝒲))] {f : SU κ 𝒲} {hf : f ∈ fx (πS κ 𝒲) (Kv _ v)}
end LocalCoefficients.SymplecticLocalCoefficients
end
end
