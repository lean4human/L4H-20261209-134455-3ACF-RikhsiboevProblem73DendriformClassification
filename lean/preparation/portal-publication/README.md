# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is either of the printed two-dimensional dendriform classifications correct? (Rikhsiboev, Problem 7.3)

## Original statement

    Rikhsiboev asks for a check of the printed lists of two-dimensional dendriform algebras in Rakhimov and Bekbaev, Theorem 3.3 in characteristic \(2\) and Theorem 3.4 in characteristic \(3\).
    
    Over a field \(F\) of the indicated characteristic, a listed pair is valid if both products are nonzero and satisfy the dendriform identities. A list is exhaustive if every two-dimensional dendriform algebra over \(F\) with both products nonzero is isomorphic to a listed pair at an allowed parameter value.
    
    Does either printed list give valid and exhaustive representatives over even one field of its indicated characteristic?

## Source or original work

    Ikrom M. Rikhsiboev, Classification problems for diassociative and dendriform algebras: a survey, arXiv:2611.19249v2 (2026). Problem 7.3, §7, printed p. 10, referring to Remark 5.2 on p. 9 and to [72], Theorems 3.3 and 3.4 on printed pp. 916–918 of the journal article.

## Definitions and assumptions

    The two products \(\prec\) and \(\succ\) are \(F\)-bilinear on \(F^2\). For every \(x,y,z\in F^2\) the dendriform identities are
    \[
    \begin{aligned}
    (x\prec y)\prec z &= x\prec(y\prec z+y\succ z),\\
    (x\succ y)\prec z &= x\succ(y\prec z),\\
    (x\prec y+x\succ y)\succ z &= x\succ(y\succ z).
    \end{aligned}
    \]
    An isomorphism is an invertible \(F\)-linear map preserving each product. The two matrices in each printed entry encode \(\prec\) and \(\succ\), with columns ordered \(11,12,21,22\) in the standard basis of \(F^2\). All table parameters lie in \(F\) and obey the restrictions printed in the corresponding theorem.
