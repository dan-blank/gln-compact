import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.HaarPoissonSummation
import GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Tamagawa
import GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.AdeleTruncation

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Filter Topology
open RamanujanBound.Change.Compare (trunc)
open scoped Classical
export Analysis.Standard (whole mem_whole mem_compact valued_det Satake Inverts inverts inverts_inv)
export RamanujanBound.Statement (maximalCompact matrixAt adeleAt)
export RamanujanBound.Cusp (comp comp_matrixAt comp_matrixAt_ne ev_adeleAt ev_adeleAt_ne arch_adeleAt)

variable [Rank] {v w : Place F} {S : Finset (Place F)}

variable (v) in
def mat : AdelicMatrices →+* Matrix (Fin n) (Fin n) (v.adicCompletion F) := (ev v).mapMatrix

variable (v) in
def emb (a : Matrix (Fin n) (Fin n) (v.adicCompletion F)) : AdelicMatrices := a.map (adeleAt v)

abbrev Inf := AdelicMatrixIndex → mixedEmbedding.mixedSpace F

def infinite : AdelicMatrices →+ Inf := .mk' (fun x p => arch (x p.1 p.2)) fun _ _ => funext fun _ => map_add ..

@[simp] theorem infinite_emb (a) : infinite (emb v a) = 0 := funext fun _ => arch_adeleAt _
@[simp] theorem mat_emb (a) : mat v (emb v a) = a := Matrix.ext fun _ _ => ev_adeleAt _
@[simp] theorem mat_matrixAt (a : GL (Fin n) _) : mat v (matrixAt v a).1 = a := congrArg Units.val (comp_matrixAt a)
@[simp] theorem det_mat (x) : (mat v x).det = ev v x.det := (RingHom.map_det ..).symm
@[fun_prop] theorem continuous_mat : Continuous (mat v) := continuous_id.matrix_map (continuous_ev v)
@[fun_prop] theorem continuous_infinite : Continuous infinite := continuous_pi fun _ => continuous_arch.comp (continuous_id.matrix_elem ..)

end SteinbergForms.Actual.Linear
