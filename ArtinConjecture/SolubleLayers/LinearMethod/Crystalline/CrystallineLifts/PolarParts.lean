import ArtinConjecture.SolubleLayers.LinearMethod.Characters.PeriodRings.PolarPart
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.Characters
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
open PadicHodge (Γ Qp σD epsL)
open P (toPadicComplex₂ BdRScalarExtension)
open P.DeRhamPeriods₂ hiding cob
open Blk hiding cp H
open CharacterCase.PeriodRingComparison
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {k j : ℕ} {b c : BdRScalarExtension p} {x y l l' : Per p ℂ_[p]}
  {χ η : K.fixingSubgroup →ₜ* (Qp p)ˣ} {n m : Emb p K → ℤ}

variable (p) in
def tP : Per p ℂ_[p] := (exists_t p).choose
theorem isT : IsT₀ (tP p) := (exists_t p).choose_spec

variable (k b x) in
def Tr : Prop := ∀ w : Weil p, Cor (fun t => al (nw w ^ k) * (σD t (tt p k) * cp (t * gal w) b)) (res₀ (w • x))

theorem Tr.add (h : Tr k b x) (h' : Tr k c y) : Tr k (b + c) (x + y) := fun w =>
  ((h w).add (h' w)).congr (fun t => by rw [map_add]; ring) (by rw [smul_add, map_add])
theorem Tr.mul (h : Tr k b x) (h' : Tr j c y) : Tr (k + j) (b * c) (x * y) := fun w =>
  ((h w).mul (h' w)).congr (fun t => by simp only [Nat.cast_add, tt_add, pow_add, map_mul]; ring) (by rw [smul_mul', map_mul])
theorem tr_one (k) : Tr k 1 (tP p ^ k) := fun w => (Cor.pure (nw w ^ k) (PadicHodge.tB p _ ^ k)).congr (fun t => by rw [dr_tB_pow, map_one, mul_one])
  (by rw [smul_pow', isT.2, smul_pow, map_smul, map_pow res₀, isT.1, map_pow, map_pow])
theorem Tr.up (h : Tr k b x) (j) : Tr (k + j) b (x * tP p ^ j) := by simpa only [mul_one] using h.mul (tr_one j)
theorem Tr.act (h : Tr k b x) (v : Weil p) : Tr k (nw v ^ k • ga (gal v) b) (v • x) := fun w => (h (w * v)).congr (fun t => by
  have : nw (w * v) = nw w * nw v := by
    rw [nw, nw, nw, show deg (w * v) = deg w + deg v by simp, zpow_add₀ (mod_cast hp.out.ne_zero), map_mul, ε_mul, Units.val_mul]; ring
  simp only [this, mul_pow, map_mul, component_smul, component_galoisAction, mul_assoc t]; ring) (by rw [mul_smul])

def Rel (l : Per p ℂ_[p]) (b : BdRScalarExtension p) (y : Per p ℂ_[p]) : Prop := ∃ k x, Tr k b x ∧ tP p ^ k * y = l * x

theorem Rel.add : Rel l b x → Rel l c y → Rel l (b + c) (x + y) := fun ⟨k, _, h, e⟩ ⟨j, _, h', e'⟩ =>
  ⟨_, _, (h.up j).add (add_comm j k ▸ h'.up k), by linear_combination tP p ^ j * e + tP p ^ k * e'⟩
theorem Rel.mul : Rel l b x → Rel l' c y → Rel (l * l') (b * c) (x * y) := fun ⟨_, _, h, e⟩ ⟨_, _, h', e'⟩ =>
  ⟨_, _, h.mul h', by rw [pow_add, mul_mul_mul_comm, e, e']; ring⟩
variable (F : Frame K) (p2 : p ≠ 2)
include F p2

theorem t_reg : IsLeftRegular (tP p) := fun a b h => Per.res_injective (.pure 0) ((isT.reg F p2).1 (by simpa only [map_mul] using congrArg res₀ h))

theorem Rel.unique : Rel l b x → Rel l b y → x = y := fun ⟨k, _, h, e⟩ ⟨j, _, h', e'⟩ => (t_reg F p2).pow (k + j) <| by
  have := Per.res_injective _ ((h.up j 1).eq (h'.up k 1) fun t => by rw [add_comm])
  rw [one_smul, one_smul] at this
  linear_combination tP p ^ j * e - tP p ^ k * e' + l * this

end ArtinSoluble.L.Crys.CrystallineLifts
