# Proof

Write a physical trace-preserving qubit map as $r\mapsto(Mr+t)/s$ in Pauli coordinates, with $s>0$. The normalized Choi state uses the input reference first and $|\Phi^+\rangle=(|00\rangle+|11\rangle)/\sqrt2$. Let $J$ be this state. Coefficients and signs follow by expanding

$$4sJ = sI_4 + I\otimes (t\cdot\sigma)+\sum_{ij}M_{ij}\sigma_j^T\otimes\sigma_i.$$

Partial transpose on the reference removes the transposes on the three reference Pauli matrices. Put $k=|t|^2+\|M\|_F^2$. Direct expansion gives the determinant

$$D_\epsilon=(s^2-k)^2-4\big(\|\operatorname{cof}M\|_F^2+|M^Tt|^2-2\epsilon s\det M\big).$$

Here $D_+$ is $\det(4sJ)$ and $D_-$ is $\det(4sJ^\Gamma)$. For $4sJ$, the elementary symmetric eigenvalue polynomials of degrees one through three are $4s$, $6s^2-2k$, and $4s^3-4sk+8\det M$. They and $D_+$ are all nonnegative precisely when this Hermitian matrix has nonnegative eigenvalues: the polynomial $\prod_i(x+\lambda_i)$ has no positive real root if all its coefficients are nonnegative. Complete positivity is equivalent to Choi positivity. For physical two-qubit states $D_-\ge0$ is equivalent to separability by the determinant criterion of Augusiak, Demianowicz and Horodecki. [Determinant criterion](https://doi.org/10.1103/PhysRevA.77.030301)

For the proposed noise take $s=33$, $M=\operatorname{diag}(26,19,17)$, $t=(2,0,9)$. Its $4sJ$ has rows $(59,2,0,45)$, $(2,7,7,0)$, $(0,7,25,2)$, $(45,0,2,41)$. Its leading principal minors are 59, 409, 7334 and 41388. Sylvester's criterion gives positive definiteness. The trace-preserving normalization is already built into the affine action.

Every unitary conjugation is a Bloch rotation. Represent it by a nonzero real quaternion $q=(w,x,y,z)$, with $n=w^2+x^2+y^2+z^2$. The numerator $R$ of its rotation matrix is the standard quadratic matrix obtained by $v\mapsto qv\bar q$ on imaginary quaternions. Its denominator is $n$. The corresponding unitary is $(wI-i(xX+yY+zZ))/\sqrt n$ up to phase. Homogeneous composition is $(s,M,t)\circ(d,A,u)=(sd,MA,Mu+dt)$.

With filters $q_1=(19,0,1,0)$ followed by $q_2=(15,0,1,0)$, direct substitution in $\phi R_2\phi R_1\phi$ gives the negative value in the README for $D_-/s_{\rm total}^4$. The integer vector $v=(-23,113,-59,12)^T$ gives $v^T J^\Gamma v=-159865/66819951$ on the normalized Choi state. Hence $N_U(\phi)\ge4$. With two noise uses and identity filter the same determinant is $-38990423705/52089208083$, so $n(\phi)\ge3$.

For identical filters form $P(q)=D_-(\phi R_q\phi R_q\phi)$ without dividing by the total homogeneous scale $33^3 n^2$. This is an integer homogeneous polynomial of degree 16. Its sign at nonzero $q$ agrees with the physical determinant. One certificate cuts each quaternion orthant into simplicial cones. On a cone, write $q$ as a nonnegative combination of its signed generators and expand $P$. Nonnegative coefficients certify the entire cone. Subdivide a simplex through its longest edge midpoint whenever the coefficient test has not yet succeeded. The eight sign choices for $(x,y,z)$ with $w\ge0$ suffice because $P(-q)=P(q)$. The two child simplices cover their parent including its boundary. The eight trees together check every real direction. The second certificate uses the invertible real change $q=(20u,x,u+20v,z)$. Group its polynomial by the total degree in $x,z$. Each group's terms split into nonnegative monomial squares and binary forms $A m^2+Bmn+C n^2$ with $A>0$ and $B^2\le4AC$. All coefficients and residual diagonal weights are integers. Expanding these forms gives the original polynomial, proving $P\ge0$.

Thus $n(U\phi)\le3$ for every $U$. The identity achieves 3. This contradicts the second equality in Eq. (73). No comparison between $N$ and $N_U$ on this noise is needed.
