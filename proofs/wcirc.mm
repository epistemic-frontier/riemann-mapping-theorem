
${
  rmwt032.1 $e |- ( ph -> A e. RR+ ) $.
  $( Shared derivation using simp1d, mpbid, simpr, syl2anc, renegcld. $)
  rmwt032 $p |- ( ( ph /\ x e. ( -u A [,] ( -u A + ( 2 x. A ) ) ) ) -> x e. RR
    ) $=
    wph vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc co wcel wa vx cv cr
      wcel cA cneg vx cv cle wbr vx cv cA cneg c2 cA cmul co caddc co cle wbr
      wph vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc co wcel wa vx cv
      cA cneg cA cneg c2 cA cmul co caddc co cicc co wcel vx cv cr wcel cA
      cneg vx cv cle wbr vx cv cA cneg c2 cA cmul co caddc co cle wbr w3a wph
      vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc co wcel simpr wph vx
      cv cA cneg cA cneg c2 cA cmul co caddc co cicc co wcel wa cA cneg cr
      wcel cA cneg c2 cA cmul co caddc co cr wcel vx cv cA cneg cA cneg c2 cA
      cmul co caddc co cicc co wcel vx cv cr wcel cA cneg vx cv cle wbr vx cv
      cA cneg c2 cA cmul co caddc co cle wbr w3a wb wph vx cv cA cneg cA cneg
      c2 cA cmul co caddc co cicc co wcel wa cA wph vx cv cA cneg cA cneg c2
      cA cmul co caddc co cicc co wcel wa cA wph cA crp wcel vx cv cA cneg cA
      cneg c2 cA cmul co caddc co cicc co wcel rmwt032.1 adantr rpred renegcld
      wph vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc co wcel wa cA cneg
      c2 cA cmul co wph vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc co
      wcel wa cA wph vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc co wcel
      wa cA wph cA crp wcel vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc
      co wcel rmwt032.1 adantr rpred renegcld wph vx cv cA cneg cA cneg c2 cA
      cmul co caddc co cicc co wcel wa c2 cA cmul co wph vx cv cA cneg cA cneg
      c2 cA cmul co caddc co cicc co wcel wa c2 cA c2 crp wcel wph vx cv cA
      cneg cA cneg c2 cA cmul co caddc co cicc co wcel wa 2rp a1i wph cA crp
      wcel vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc co wcel rmwt032.1
      adantr rpmulcld rpred readdcld cA cneg cA cneg c2 cA cmul co caddc co vx
      cv elicc2 syl2anc mpbid simp1d $.
$}

${
  rmcs136.1 $e |- ( ph -> ( y e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    |-> ( ( ( ( .|| ` y ) - ( .|| ` 0 ) ) / ( y ^ 2 ) ) - ( ( ( CC _D .|| ) `
    0 ) x. ( 1 / y ) ) ) ) e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    -cn-> CC ) ) $.
  rmcs136.2 $e |- ( ph -> A e. RR+ ) $.
  rmcs136.3 $e |- ( ph -> ( 2 x. A ) < 1 ) $.
  rmcs136.4 $e |- ( ( ph /\ x e. ( -u A [,] ( -u A + ( 2 x. A ) ) ) ) -> B e.
    RR ) $.
  rmcs136.5 $e |- ( ( ph /\ x e. ( -u A [,] ( -u A + ( 2 x. A ) ) ) ) -> C e.
    RR ) $.
  rmcs136.6 $e |- ( ( ph /\ x e. ( -u A [,] ( -u A + ( 2 x. A ) ) ) ) -> ( A
    <_ ( abs ` ( B + ( _i x. C ) ) ) /\ ( abs ` ( B + ( _i x. C ) ) ) <_ ( 2
    x. A ) ) ) $.
  $( Shared derivation using ffvelcdmd, syl, adantr, cncff, rmanwpt. $)
  rmcs136 $p |- ( ( ph /\ x e. ( -u A [,] ( -u A + ( 2 x. A ) ) ) ) -> ( ( y
    e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( .|| ` y ) - (
    .|| ` 0 ) ) / ( y ^ 2 ) ) - ( ( ( CC _D .|| ) ` 0 ) x. ( 1 / y ) ) ) ) ` (
    B + ( _i x. C ) ) ) e. CC ) $=
    wph vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc co wcel wa cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc cB ci cC cmul co caddc co vy
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vy cv c.pa cfv cc0 c.pa
      cfv cmin co vy cv c2 cexp co cdiv co cc0 cc c.pa cdv co cfv c1 vy cv
      cdiv co cmul co cmin co cmpt wph vx cv cA cneg cA cneg c2 cA cmul co
      caddc co cicc co wcel wa vy cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vy cv c.pa cfv cc0 c.pa cfv cmin co vy cv c2 cexp co cdiv co cc0 cc
      c.pa cdv co cfv c1 vy cv cdiv co cmul co cmin co cmpt cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc ccncf co wcel cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif cc vy cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      vy cv c.pa cfv cc0 c.pa cfv cmin co vy cv c2 cexp co cdiv co cc0 cc c.pa
      cdv co cfv c1 vy cv cdiv co cmul co cmin co cmpt wf wph vy cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif vy cv c.pa cfv cc0 c.pa cfv cmin co vy
      cv c2 cexp co cdiv co cc0 cc c.pa cdv co cfv c1 vy cv cdiv co cmul co
      cmin co cmpt cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc ccncf co
      wcel vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc co wcel rmcs136.1
      adantr cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc vy cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif vy cv c.pa cfv cc0 c.pa cfv cmin co vy
      cv c2 cexp co cdiv co cc0 cc c.pa cdv co cfv c1 vy cv cdiv co cmul co
      cmin co cmpt cncff syl wph vx cv cA cneg cA cneg c2 cA cmul co caddc co
      cicc co wcel wa cA cB ci cC cmul co caddc co wph cA crp wcel vx cv cA
      cneg cA cneg c2 cA cmul co caddc co cicc co wcel rmcs136.2 adantr wph c2
      cA cmul co c1 clt wbr vx cv cA cneg cA cneg c2 cA cmul co caddc co cicc
      co wcel rmcs136.3 adantr wph vx cv cA cneg cA cneg c2 cA cmul co caddc
      co cicc co wcel wa cB cC rmcs136.4 rmcs136.5 rmrtpoint wph vx cv cA cneg
      cA cneg c2 cA cmul co caddc co cicc co wcel wa cA cB ci cC cmul co caddc
      co cabs cfv cle wbr cB ci cC cmul co caddc co cabs cfv c2 cA cmul co cle
      wbr rmcs136.6 simpld wph vx cv cA cneg cA cneg c2 cA cmul co caddc co
      cicc co wcel wa cA cB ci cC cmul co caddc co cabs cfv cle wbr cB ci cC
      cmul co caddc co cabs cfv c2 cA cmul co cle wbr rmcs136.6 simprd rmanwpt
      ffvelcdmd $.
$}

${
  $d ./ z $.
  $d .|| z $.
  $d A z $.
  $d B z $.
  $d C z $.
  $d D z $.
  $d ph y $.
  $d x z $.
  rmts072.1 $e |- ( ph -> D e. RR+ ) $.
  rmts072.2 $e |- ( ph -> ( 2 x. D ) < 1 ) $.
  rmts072.3 $e |- ( ( ph /\ y e. ( -u D [,] ( -u D + ( 2 x. D ) ) ) ) -> A e.
    RR ) $.
  rmts072.4 $e |- ( ( ph /\ y e. ( -u D [,] ( -u D + ( 2 x. D ) ) ) ) -> B e.
    RR ) $.
  rmts072.5 $e |- ( ( ph /\ y e. ( -u D [,] ( -u D + ( 2 x. D ) ) ) ) -> ( D
    <_ ( abs ` ( A + ( _i x. B ) ) ) /\ ( abs ` ( A + ( _i x. B ) ) ) <_ ( 2
    x. D ) ) ) $.
  rmts072.6 $e |- ( ph -> .|| e. RR+ ) $.
  rmts072.7 $e |- ( ph -> ./ e. RR+ ) $.
  rmts072.8 $e |- ( ph -> ( 2 x. D ) < ./ ) $.
  rmts072.9 $e |- ( ph -> A. z e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    ( ( abs ` z ) < ./ -> ( abs ` ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \
    { 0 } ) |-> ( ( ( ( C ` x ) - ( C ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D C )
    ` 0 ) x. ( 1 / x ) ) ) ) ` z ) ) <_ ( .|| / ( abs ` z ) ) ) ) $.
  rmts072.10 $e |- ( ph -> ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    |-> ( ( ( ( C ` x ) - ( C ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D C ) ` 0 ) x.
    ( 1 / x ) ) ) ) e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) -cn-> CC
    ) ) $.
  $( Shared derivation using ralrimiva, rmanwub, adantr, adantr, rmrtpoint. $)
  rmts072 $p |- ( ph -> A. y e. ( -u D [,] ( -u D + ( 2 x. D ) ) ) ( abs ` ( (
    x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( C ` x ) - ( C
    ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D C ) ` 0 ) x. ( 1 / x ) ) ) ) ` ( A + (
    _i x. B ) ) ) ) <_ ( .|| / D ) ) $=
    wph cA ci cB cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cC cfv cc0 cC cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cC
      cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv c.pa cD
      cdiv co cle wbr vy cD cneg cD cneg c2 cD cmul co caddc co cicc co wph vy
      cv cD cneg cD cneg c2 cD cmul co caddc co cicc co wcel wa vx c.dv cD
      c.pa vz cC cA ci cB cmul co caddc co wph cD crp wcel vy cv cD cneg cD
      cneg c2 cD cmul co caddc co cicc co wcel rmts072.1 adantr wph c2 cD cmul
      co c1 clt wbr vy cv cD cneg cD cneg c2 cD cmul co caddc co cicc co wcel
      rmts072.2 adantr wph vy cv cD cneg cD cneg c2 cD cmul co caddc co cicc
      co wcel wa cA cB rmts072.3 rmts072.4 rmrtpoint wph vy cv cD cneg cD cneg
      c2 cD cmul co caddc co cicc co wcel wa cD cA ci cB cmul co caddc co cabs
      cfv cle wbr cA ci cB cmul co caddc co cabs cfv c2 cD cmul co cle wbr
      rmts072.5 simpld wph vy cv cD cneg cD cneg c2 cD cmul co caddc co cicc
      co wcel wa cD cA ci cB cmul co caddc co cabs cfv cle wbr cA ci cB cmul
      co caddc co cabs cfv c2 cD cmul co cle wbr rmts072.5 simprd wph c.pa crp
      wcel vy cv cD cneg cD cneg c2 cD cmul co caddc co cicc co wcel rmts072.6
      adantr wph c.dv crp wcel vy cv cD cneg cD cneg c2 cD cmul co caddc co
      cicc co wcel rmts072.7 adantr wph c2 cD cmul co c.dv clt wbr vy cv cD
      cneg cD cneg c2 cD cmul co caddc co cicc co wcel rmts072.8 adantr wph vz
      cv cabs cfv c.dv clt wbr vz cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif vx cv cC cfv cc0 cC cfv cmin co vx cv c2 cexp co cdiv co cc0 cc
      cC cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv c.pa vz
      cv cabs cfv cdiv co cle wbr wi vz cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif wral vy cv cD cneg cD cneg c2 cD cmul co caddc co cicc co wcel
      rmts072.9 adantr wph vy vx cD cA cB cC rmts072.10 rmts072.1 rmts072.2
      rmts072.3 rmts072.4 rmts072.5 rmcs136 rmanwub ralrimiva $.
$}

${
  $d ph x $.
  rmfsx246.1 $e |- ( ph -> C e. RR+ ) $.
  rmfsx246.2 $e |- ( ph -> ( 2 x. C ) < 1 ) $.
  rmfsx246.3 $e |- ( ( ph /\ x e. ( -u C [,] ( -u C + ( 2 x. C ) ) ) ) -> A e.
    RR ) $.
  rmfsx246.4 $e |- ( ( ph /\ x e. ( -u C [,] ( -u C + ( 2 x. C ) ) ) ) -> B e.
    RR ) $.
  rmfsx246.5 $e |- ( ( ph /\ x e. ( -u C [,] ( -u C + ( 2 x. C ) ) ) ) -> ( C
    <_ ( abs ` ( A + ( _i x. B ) ) ) /\ ( abs ` ( A + ( _i x. B ) ) ) <_ ( 2
    x. C ) ) ) $.
  $( Shared derivation using ralrimiva, rmanwpt, adantr, adantr, rmrtpoint. $)
  rmfsx246 $p |- ( ph -> A. x e. ( -u C [,] ( -u C + ( 2 x. C ) ) ) ( A + ( _i
    x. B ) ) e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) ) $=
    wph cA ci cB cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wcel vx cC cneg cC cneg c2 cC cmul co caddc co cicc co wph vx cv cC
      cneg cC cneg c2 cC cmul co caddc co cicc co wcel wa cC cA ci cB cmul co
      caddc co wph cC crp wcel vx cv cC cneg cC cneg c2 cC cmul co caddc co
      cicc co wcel rmfsx246.1 adantr wph c2 cC cmul co c1 clt wbr vx cv cC
      cneg cC cneg c2 cC cmul co caddc co cicc co wcel rmfsx246.2 adantr wph
      vx cv cC cneg cC cneg c2 cC cmul co caddc co cicc co wcel wa cA cB
      rmfsx246.3 rmfsx246.4 rmrtpoint wph vx cv cC cneg cC cneg c2 cC cmul co
      caddc co cicc co wcel wa cC cA ci cB cmul co caddc co cabs cfv cle wbr
      cA ci cB cmul co caddc co cabs cfv c2 cC cmul co cle wbr rmfsx246.5
      simpld wph vx cv cC cneg cC cneg c2 cC cmul co caddc co cicc co wcel wa
      cC cA ci cB cmul co caddc co cabs cfv cle wbr cA ci cB cmul co caddc co
      cabs cfv c2 cC cmul co cle wbr rmfsx246.5 simprd rmanwpt ralrimiva $.
$}
${
  $d x j t $.
  $d t F $.
  $d t T $.
  $d t D $.
  $d t R $.
  $d j F $.
  $d j T $.
  $d j D $.
  $d j R $.
  $d x F $.
  $d x T $.
  $d x D $.
  $d x R $.
  $d t ph $.
  rmanwedge1.1 $e |- ( ph -> R e. RR+ ) $.
  rmanwedge1.2 $e |- ( ph -> ( 2 x. R ) < 1 ) $.
  rmanwedge1.3 $e |- ( ph -> T e. RR+ ) $.
  rmanwedge1.4 $e |- ( ph -> D e. RR+ ) $.
  rmanwedge1.5 $e |- ( ph -> ( 2 x. R ) < D ) $.
  rmanwedge1.6 $e |- ( ph -> A. j e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) ( ( abs ` j ) < D -> ( abs ` ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    \ { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F
    ) ` 0 ) x. ( 1 / x ) ) ) ) ` j ) ) <_ ( T / ( abs ` j ) ) ) ) $.
  rmanwedge1.7 $e |- ( ph -> ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 )
    x. ( 1 / x ) ) ) ) e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) -cn->
    CC ) ) $.
  $( This edge of the small centered square lies in the punctured disk. $)
  rmanwins1 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( t + (
    _i x. -u R ) ) e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) ) $=
    wph vt vt cv cR cneg cR rmanwedge1.1 rmanwedge1.2 wph vt cR rmanwedge1.1
      rmwt032 wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa
      cR wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR
      wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co
      wcel rmanwedge1.1 adantr rpred renegcld wph vt cv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel wa cR vt cv wph cR crp wcel vt cv cR cneg
      cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge1.1 adantr wph vt
      cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel simpr rmrtsqside1
      rmfsx246 $.
  $( Uniform modulus bound for the regularized kernel on this edge. $)
  rmanwedge1 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( abs `
    ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x ) -
    ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) ` ( t
    + ( _i x. -u R ) ) ) ) <_ ( T / R ) ) $=
    wph vx vt vj vt cv cR cneg cF cT cR cD rmanwedge1.1 rmanwedge1.2 wph vt cR
      rmanwedge1.1 rmwt032 wph vt cv cR cneg cR cneg c2 cR cmul co caddc co
      cicc co wcel wa cR wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel wa cR wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel rmanwedge1.1 adantr rpred renegcld wph vt cv cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel wa cR vt cv wph cR crp wcel vt
      cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge1.1
      adantr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      simpr rmrtsqside1 rmanwedge1.3 rmanwedge1.4 rmanwedge1.5 rmanwedge1.6
      rmanwedge1.7 rmts072 $.
$}

${
  $d x j t $.
  $d t F $.
  $d t T $.
  $d t D $.
  $d t R $.
  $d j F $.
  $d j T $.
  $d j D $.
  $d j R $.
  $d x F $.
  $d x T $.
  $d x D $.
  $d x R $.
  $d t ph $.
  rmanwedge2.1 $e |- ( ph -> R e. RR+ ) $.
  rmanwedge2.2 $e |- ( ph -> ( 2 x. R ) < 1 ) $.
  rmanwedge2.3 $e |- ( ph -> T e. RR+ ) $.
  rmanwedge2.4 $e |- ( ph -> D e. RR+ ) $.
  rmanwedge2.5 $e |- ( ph -> ( 2 x. R ) < D ) $.
  rmanwedge2.6 $e |- ( ph -> A. j e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) ( ( abs ` j ) < D -> ( abs ` ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    \ { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F
    ) ` 0 ) x. ( 1 / x ) ) ) ) ` j ) ) <_ ( T / ( abs ` j ) ) ) ) $.
  rmanwedge2.7 $e |- ( ph -> ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 )
    x. ( 1 / x ) ) ) ) e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) -cn->
    CC ) ) $.
  $( This edge of the small centered square lies in the punctured disk. $)
  rmanwins2 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( t + (
    _i x. ( -u R + ( 2 x. R ) ) ) ) e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0
    } ) ) $=
    wph vt vt cv cR cneg c2 cR cmul co caddc co cR rmanwedge2.1 rmanwedge2.2
      wph vt cR rmanwedge2.1 rmwt032 wph vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel wa cR cneg c2 cR cmul co wph vt cv cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wcel wa cR wph vt cv cR cneg cR cneg c2
      cR cmul co caddc co cicc co wcel wa cR wph cR crp wcel vt cv cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel rmanwedge2.1 adantr rpred
      renegcld wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      wa cR 2rp wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co
      cicc co wcel rmanwedge2.1 adantr rmctrl086 rmut039 wph vt cv cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel wa cR vt cv wph cR crp wcel vt
      cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge2.1
      adantr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      simpr rmrtsqside2 rmfsx246 $.
  $( Uniform modulus bound for the regularized kernel on this edge. $)
  rmanwedge2 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( abs `
    ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x ) -
    ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) ` ( t
    + ( _i x. ( -u R + ( 2 x. R ) ) ) ) ) ) <_ ( T / R ) ) $=
    wph vx vt vj vt cv cR cneg c2 cR cmul co caddc co cF cT cR cD rmanwedge2.1
      rmanwedge2.2 wph vt cR rmanwedge2.1 rmwt032 wph vt cv cR cneg cR cneg c2
      cR cmul co caddc co cicc co wcel wa cR cneg c2 cR cmul co wph vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR wph vt cv cR cneg
      cR cneg c2 cR cmul co caddc co cicc co wcel wa cR wph cR crp wcel vt cv
      cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge2.1 adantr
      rpred renegcld wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co
      wcel wa cR 2rp wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel rmanwedge2.1 adantr rmctrl086 rmut039 wph vt cv cR cneg
      cR cneg c2 cR cmul co caddc co cicc co wcel wa cR vt cv wph cR crp wcel
      vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge2.1
      adantr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      simpr rmrtsqside2 rmanwedge2.3 rmanwedge2.4 rmanwedge2.5 rmanwedge2.6
      rmanwedge2.7 rmts072 $.
$}

${
  $d x j t $.
  $d t F $.
  $d t T $.
  $d t D $.
  $d t R $.
  $d j F $.
  $d j T $.
  $d j D $.
  $d j R $.
  $d x F $.
  $d x T $.
  $d x D $.
  $d x R $.
  $d t ph $.
  rmanwedge3.1 $e |- ( ph -> R e. RR+ ) $.
  rmanwedge3.2 $e |- ( ph -> ( 2 x. R ) < 1 ) $.
  rmanwedge3.3 $e |- ( ph -> T e. RR+ ) $.
  rmanwedge3.4 $e |- ( ph -> D e. RR+ ) $.
  rmanwedge3.5 $e |- ( ph -> ( 2 x. R ) < D ) $.
  rmanwedge3.6 $e |- ( ph -> A. j e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) ( ( abs ` j ) < D -> ( abs ` ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    \ { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F
    ) ` 0 ) x. ( 1 / x ) ) ) ) ` j ) ) <_ ( T / ( abs ` j ) ) ) ) $.
  rmanwedge3.7 $e |- ( ph -> ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 )
    x. ( 1 / x ) ) ) ) e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) -cn->
    CC ) ) $.
  $( This edge of the small centered square lies in the punctured disk. $)
  rmanwins3 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( -u R
    + ( 2 x. R ) ) + ( _i x. t ) ) e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0
    } ) ) $=
    wph vt cR cneg c2 cR cmul co caddc co vt cv cR rmanwedge3.1 rmanwedge3.2
      wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR cneg
      c2 cR cmul co wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co
      wcel wa cR wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      wa cR wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel rmanwedge3.1 adantr rpred renegcld wph vt cv cR cneg cR cneg c2
      cR cmul co caddc co cicc co wcel wa cR 2rp wph cR crp wcel vt cv cR cneg
      cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge3.1 adantr
      rmctrl086 rmut039 wph vt cR rmanwedge3.1 rmwt032 wph vt cv cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel wa cR vt cv wph cR crp wcel vt
      cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge3.1
      adantr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      simpr rmrtsqside3 rmfsx246 $.
  $( Uniform modulus bound for the regularized kernel on this edge. $)
  rmanwedge3 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( abs `
    ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x ) -
    ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) ` ( (
    -u R + ( 2 x. R ) ) + ( _i x. t ) ) ) ) <_ ( T / R ) ) $=
    wph vx vt vj cR cneg c2 cR cmul co caddc co vt cv cF cT cR cD rmanwedge3.1
      rmanwedge3.2 wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co
      wcel wa cR cneg c2 cR cmul co wph vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel wa cR wph vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel wa cR wph cR crp wcel vt cv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel rmanwedge3.1 adantr rpred renegcld wph vt
      cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR 2rp wph cR
      crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      rmanwedge3.1 adantr rmctrl086 rmut039 wph vt cR rmanwedge3.1 rmwt032 wph
      vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR vt cv
      wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co
      wcel rmanwedge3.1 adantr wph vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel simpr rmrtsqside3 rmanwedge3.3 rmanwedge3.4 rmanwedge3.5
      rmanwedge3.6 rmanwedge3.7 rmts072 $.
$}

${
  $d x j t $.
  $d t F $.
  $d t T $.
  $d t D $.
  $d t R $.
  $d j F $.
  $d j T $.
  $d j D $.
  $d j R $.
  $d x F $.
  $d x T $.
  $d x D $.
  $d x R $.
  $d t ph $.
  rmanwedge4.1 $e |- ( ph -> R e. RR+ ) $.
  rmanwedge4.2 $e |- ( ph -> ( 2 x. R ) < 1 ) $.
  rmanwedge4.3 $e |- ( ph -> T e. RR+ ) $.
  rmanwedge4.4 $e |- ( ph -> D e. RR+ ) $.
  rmanwedge4.5 $e |- ( ph -> ( 2 x. R ) < D ) $.
  rmanwedge4.6 $e |- ( ph -> A. j e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) ( ( abs ` j ) < D -> ( abs ` ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    \ { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F
    ) ` 0 ) x. ( 1 / x ) ) ) ) ` j ) ) <_ ( T / ( abs ` j ) ) ) ) $.
  rmanwedge4.7 $e |- ( ph -> ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 )
    x. ( 1 / x ) ) ) ) e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) -cn->
    CC ) ) $.
  $( This edge of the small centered square lies in the punctured disk. $)
  rmanwins4 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( -u R +
    ( _i x. t ) ) e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) ) $=
    wph vt cR cneg vt cv cR rmanwedge4.1 rmanwedge4.2 wph vt cv cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel wa cR wph vt cv cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wcel wa cR wph cR crp wcel vt cv cR cneg
      cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge4.1 adantr rpred
      renegcld wph vt cR rmanwedge4.1 rmwt032 wph vt cv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel wa cR vt cv wph cR crp wcel vt cv cR cneg
      cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge4.1 adantr wph vt
      cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel simpr rmrtsqside4
      rmfsx246 $.
  $( Uniform modulus bound for the regularized kernel on this edge. $)
  rmanwedge4 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( abs `
    ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x ) -
    ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) ` (
    -u R + ( _i x. t ) ) ) ) <_ ( T / R ) ) $=
    wph vx vt vj cR cneg vt cv cF cT cR cD rmanwedge4.1 rmanwedge4.2 wph vt cv
      cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR wph vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR wph cR crp wcel
      vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge4.1
      adantr rpred renegcld wph vt cR rmanwedge4.1 rmwt032 wph vt cv cR cneg
      cR cneg c2 cR cmul co caddc co cicc co wcel wa cR vt cv wph cR crp wcel
      vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmanwedge4.1
      adantr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      simpr rmrtsqside4 rmanwedge4.3 rmanwedge4.4 rmanwedge4.5 rmanwedge4.6
      rmanwedge4.7 rmts072 $.
$}

${
  $d x j t $.
  $d t F $.
  $d t T $.
  $d t D $.
  $d t R $.
  $d j F $.
  $d j T $.
  $d j D $.
  $d j R $.
  $d x F $.
  $d x T $.
  $d x D $.
  $d x R $.
  $d t ph $.
  rmanwside.1 $e |- ( ph -> R e. RR+ ) $.
  rmanwside.2 $e |- ( ph -> ( 2 x. R ) < 1 ) $.
  rmanwside.3 $e |- ( ph -> T e. RR+ ) $.
  rmanwside.4 $e |- ( ph -> D e. RR+ ) $.
  rmanwside.5 $e |- ( ph -> ( 2 x. R ) < D ) $.
  rmanwside.6 $e |- ( ph -> A. j e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) ( ( abs ` j ) < D -> ( abs ` ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    \ { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F
    ) ` 0 ) x. ( 1 / x ) ) ) ) ` j ) ) <_ ( T / ( abs ` j ) ) ) ) $.
  rmanwside.7 $e |- ( ph -> ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x.
    ( 1 / x ) ) ) ) e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) -cn-> CC
    ) ) $.
  $( Sum the four edge bounds. No assumption about continuity at the center is
    needed. $)
  rmanwside $p |- ( ph -> ( abs ` ( ( S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) (
    ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x ) - (
    F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) ` ( t +
    ( _i x. -u R ) ) ) _d t - S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( x e. (
    ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 )
    ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) ` ( t + ( _i x.
    ( -u R + ( 2 x. R ) ) ) ) ) _d t ) + ( _i x. ( S. ( -u R [,] ( -u R + ( 2
    x. R ) ) ) ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( (
    ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x )
    ) ) ) ` ( ( -u R + ( 2 x. R ) ) + ( _i x. t ) ) ) _d t - S. ( -u R [,] (
    -u R + ( 2 x. R ) ) ) ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x.
    ( 1 / x ) ) ) ) ` ( -u R + ( _i x. t ) ) ) _d t ) ) ) ) <_ ( 8 x. T ) ) $=
    wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR cneg
      cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv
      cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv
      c1 vx cv cdiv co cmul co cmin co cmpt cfv citg vt cR cneg cR cneg c2 cR
      cmul co caddc co cicc co vt cv ci cR cneg c2 cR cmul co caddc co cmul co
      caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx
      cv cdiv co cmul co cmin co cmpt cfv citg cmin co ci vt cR cneg cR cneg
      c2 cR cmul co caddc co cicc co cR cneg c2 cR cmul co caddc co ci vt cv
      cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv
      cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv
      c1 vx cv cdiv co cmul co cmin co cmpt cfv citg vt cR cneg cR cneg c2 cR
      cmul co caddc co cicc co cR cneg ci vt cv cmul co caddc co vx cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co
      vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co
      cmin co cmpt cfv citg cmin co cmul co caddc co cabs cfv c4 c2 cR cmul co
      cmul co cT cR cdiv co cmul co c8 cT cmul co cle wph vt cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif c2 cR cmul co vx cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cT cR
      cdiv co cR cneg cR cneg wph cR wph cR rmanwside.1 rpred renegcld wph cR
      wph cR rmanwside.1 rpred renegcld wph cR 2rp rmanwside.1 rmctrl086
      rmanwside.7 wph vx vt cD cR cT vj cF rmanwside.1 rmanwside.2 rmanwside.3
      rmanwside.4 rmanwside.5 rmanwside.6 rmanwside.7 rmanwins1 wph vx vt cD
      cR cT vj cF rmanwside.1 rmanwside.2 rmanwside.3 rmanwside.4 rmanwside.5
      rmanwside.6 rmanwside.7 rmanwins2 wph vx vt cD cR cT vj cF rmanwside.1
      rmanwside.2 rmanwside.3 rmanwside.4 rmanwside.5 rmanwside.6 rmanwside.7
      rmanwins3 wph vx vt cD cR cT vj cF rmanwside.1 rmanwside.2 rmanwside.3
      rmanwside.4 rmanwside.5 rmanwside.6 rmanwside.7 rmanwins4 wph cT cR cdiv
      co wph cT cR rmanwside.3 rmanwside.1 rpdivcld rpred wph vx vt cD cR cT
      vj cF rmanwside.1 rmanwside.2 rmanwside.3 rmanwside.4 rmanwside.5
      rmanwside.6 rmanwside.7 rmanwedge1 wph vx vt cD cR cT vj cF rmanwside.1
      rmanwside.2 rmanwside.3 rmanwside.4 rmanwside.5 rmanwside.6 rmanwside.7
      rmanwedge2 wph vx vt cD cR cT vj cF rmanwside.1 rmanwside.2 rmanwside.3
      rmanwside.4 rmanwside.5 rmanwside.6 rmanwside.7 rmanwedge3 wph vx vt cD
      cR cT vj cF rmanwside.1 rmanwside.2 rmanwside.3 rmanwside.4 rmanwside.5
      rmanwside.6 rmanwside.7 rmanwedge4 rmexbside wph cR cT rmanwside.1
      rmanwside.3 rmanwcan breqtrd $.
$}
${
  $d A v $.
  $d A x $.
  $d A z $.
  $d B v $.
  $d B x $.
  $d B z $.
  $d ph x $.
  $d ph y $.
  $d ps x $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  rmwide054.1 $e |- ( ( ( ph /\ y e. RR+ ) /\ ps ) -> ( 2 x. y ) e. RR+ ) $.
  rmwide054.2 $e |- ( ( ( ph /\ y e. RR+ ) /\ ps ) -> u e. RR+ ) $.
  rmwide054.3 $e |- ( ( ( ph /\ y e. RR+ ) /\ ps ) -> ps ) $.
  rmwide054.4 $e |- ( ( ( ph /\ y e. RR+ ) /\ ps ) -> ( ( 2 x. y ) < u <-> ps
    ) ) $.
  rmwide054.5 $e |- ( ( ( ph /\ y e. RR+ ) /\ ps ) -> ( u <_ w /\ u <_ 1 ) )
    $.
  rmwide054.6 $e |- ( ph -> B e. RR+ ) $.
  rmwide054.7 $e |- ( ( ph /\ y e. RR+ ) -> ( w e. RR+ /\ A. v e. ( ( 0 ( ball
    ` ( abs o. - ) ) 1 ) \ { 0 } ) ( ( abs ` v ) < w -> ( abs ` ( ( z e. ( ( 0
    ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( A ` z ) - ( A ` 0 ) ) /
    ( z ^ 2 ) ) - ( ( ( CC _D A ) ` 0 ) x. ( 1 / z ) ) ) ) ` v ) ) <_ ( B / (
    abs ` v ) ) ) ) ) $.
  rmwide054.8 $e |- ( ( ( ph /\ y e. RR+ ) /\ ps ) -> w e. RR+ ) $.
  rmwide054.9 $e |- ( ph -> ( z e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    |-> ( ( ( ( A ` z ) - ( A ` 0 ) ) / ( z ^ 2 ) ) - ( ( ( CC _D A ) ` 0 ) x.
    ( 1 / z ) ) ) ) e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) -cn-> CC
    ) ) $.
  $( Shared derivation using rmrg384, rmanwside, adantr, simpr, ltletrd. $)
  rmwide054 $p |- ( ph -> A. y e. RR+ ( ps -> ( abs ` ( ( S. ( -u y [,] ( -u y
    + ( 2 x. y ) ) ) ( ( z e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |->
    ( ( ( ( A ` z ) - ( A ` 0 ) ) / ( z ^ 2 ) ) - ( ( ( CC _D A ) ` 0 ) x. ( 1
    / z ) ) ) ) ` ( x + ( _i x. -u y ) ) ) _d x - S. ( -u y [,] ( -u y + ( 2
    x. y ) ) ) ( ( z e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( (
    ( A ` z ) - ( A ` 0 ) ) / ( z ^ 2 ) ) - ( ( ( CC _D A ) ` 0 ) x. ( 1 / z )
    ) ) ) ` ( x + ( _i x. ( -u y + ( 2 x. y ) ) ) ) ) _d x ) + ( _i x. ( S. (
    -u y [,] ( -u y + ( 2 x. y ) ) ) ( ( z e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) \ { 0 } ) |-> ( ( ( ( A ` z ) - ( A ` 0 ) ) / ( z ^ 2 ) ) - ( ( ( CC _D
    A ) ` 0 ) x. ( 1 / z ) ) ) ) ` ( ( -u y + ( 2 x. y ) ) + ( _i x. x ) ) )
    _d x - S. ( -u y [,] ( -u y + ( 2 x. y ) ) ) ( ( z e. ( ( 0 ( ball ` ( abs
    o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( A ` z ) - ( A ` 0 ) ) / ( z ^ 2 ) ) - (
    ( ( CC _D A ) ` 0 ) x. ( 1 / z ) ) ) ) ` ( -u y + ( _i x. x ) ) ) _d x ) )
    ) ) <_ ( 8 x. B ) ) ) $=
    wph wps vx vy cv cneg vy cv cneg c2 vy cv cmul co caddc co cicc co vx cv
      ci vy cv cneg cmul co caddc co vz cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif vz cv cA cfv cc0 cA cfv cmin co vz cv c2 cexp co cdiv co cc0 cc
      cA cdv co cfv c1 vz cv cdiv co cmul co cmin co cmpt cfv citg vx vy cv
      cneg vy cv cneg c2 vy cv cmul co caddc co cicc co vx cv ci vy cv cneg c2
      vy cv cmul co caddc co cmul co caddc co vz cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif vz cv cA cfv cc0 cA cfv cmin co vz cv c2 cexp co cdiv co
      cc0 cc cA cdv co cfv c1 vz cv cdiv co cmul co cmin co cmpt cfv citg cmin
      co ci vx vy cv cneg vy cv cneg c2 vy cv cmul co caddc co cicc co vy cv
      cneg c2 vy cv cmul co caddc co ci vx cv cmul co caddc co vz cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif vz cv cA cfv cc0 cA cfv cmin co vz cv
      c2 cexp co cdiv co cc0 cc cA cdv co cfv c1 vz cv cdiv co cmul co cmin co
      cmpt cfv citg vx vy cv cneg vy cv cneg c2 vy cv cmul co caddc co cicc co
      vy cv cneg ci vx cv cmul co caddc co vz cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vz cv cA cfv cc0 cA cfv cmin co vz cv c2 cexp co cdiv co
      cc0 cc cA cdv co cfv c1 vz cv cdiv co cmul co cmin co cmpt cfv citg cmin
      co cmul co caddc co cabs cfv c8 cB cmul co cle wbr vy crp wph vy cv crp
      wcel wa wps wa vz vx vw cv vy cv cB vv cA wph vy cv crp wcel wa vy cv
      crp wcel wps wph vy cv crp wcel simpr adantr wph vy cv crp wcel wa wps
      wa c2 vy cv cmul co vu cv c1 wph vy cv crp wcel wa wps wa c2 vy cv cmul
      co rmwide054.1 rpred wph vy cv crp wcel wa wps wa vu cv rmwide054.2
      rpred wph vy cv crp wcel wa wps wa 1red wph vy cv crp wcel wa wps wa c2
      vy cv cmul co vu cv clt wbr wps rmwide054.3 rmwide054.4 mpbird wph vy cv
      crp wcel wa wps wa vu cv vw cv cle wbr vu cv c1 cle wbr rmwide054.5
      simprd ltletrd wph vy cv crp wcel wa cB crp wcel wps wph cB crp wcel vy
      cv crp wcel rmwide054.6 adantr adantr wph vy cv crp wcel wa wps wa vw cv
      crp wcel vv cv cabs cfv vw cv clt wbr vv cv vz cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vz cv cA cfv cc0 cA cfv cmin co vz cv c2 cexp co
      cdiv co cc0 cc cA cdv co cfv c1 vz cv cdiv co cmul co cmin co cmpt cfv
      cabs cfv cB vv cv cabs cfv cdiv co cle wbr wi vv cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wral wph vy cv crp wcel wa vw cv crp wcel vv cv
      cabs cfv vw cv clt wbr vv cv vz cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vz cv cA cfv cc0 cA cfv cmin co vz cv c2 cexp co cdiv co cc0 cc cA
      cdv co cfv c1 vz cv cdiv co cmul co cmin co cmpt cfv cabs cfv cB vv cv
      cabs cfv cdiv co cle wbr wi vv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wral wa wps rmwide054.7 adantr simpld wph vy cv crp wcel wa wps wa
      c2 vy cv cmul co vu cv vw cv wph vy cv crp wcel wa wps wa c2 vy cv cmul
      co rmwide054.1 rpred wph vy cv crp wcel wa wps wa vu cv rmwide054.2
      rpred wph vy cv crp wcel wa wps wa vw cv rmwide054.8 rpred wph vy cv crp
      wcel wa wps wa c2 vy cv cmul co vu cv clt wbr wps rmwide054.3
      rmwide054.4 mpbird wph vy cv crp wcel wa wps wa vu cv vw cv cle wbr vu
      cv c1 cle wbr rmwide054.5 simpld ltletrd wph vy cv crp wcel wa wps wa vw
      cv crp wcel vv cv cabs cfv vw cv clt wbr vv cv vz cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif vz cv cA cfv cc0 cA cfv cmin co vz cv c2 cexp co
      cdiv co cc0 cc cA cdv co cfv c1 vz cv cdiv co cmul co cmin co cmpt cfv
      cabs cfv cB vv cv cabs cfv cdiv co cle wbr wi vv cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wral wph vy cv crp wcel wa vw cv crp wcel vv cv
      cabs cfv vw cv clt wbr vv cv vz cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vz cv cA cfv cc0 cA cfv cmin co vz cv c2 cexp co cdiv co cc0 cc cA
      cdv co cfv c1 vz cv cdiv co cmul co cmin co cmpt cfv cabs cfv cB vv cv
      cabs cfv cdiv co cle wbr wi vv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wral wa wps rmwide054.7 adantr simprd wph vy cv crp wcel wa vz cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif vz cv cA cfv cc0 cA cfv cmin
      co vz cv c2 cexp co cdiv co cc0 cc cA cdv co cfv c1 vz cv cdiv co cmul
      co cmin co cmpt cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc ccncf
      co wcel wps wph vz cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vz cv
      cA cfv cc0 cA cfv cmin co vz cv c2 cexp co cdiv co cc0 cc cA cdv co cfv
      c1 vz cv cdiv co cmul co cmin co cmpt cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc ccncf co wcel vy cv crp wcel rmwide054.9 adantr adantr
      rmanwside rmrg384 $.
$}

${
  $d A t $.
  $d A u $.
  $d A v $.
  $d A w $.
  $d B t $.
  $d B u $.
  $d B v $.
  $d B w $.
  $d ph w $.
  $d ph z $.
  $d t v $.
  $d t w $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u z $.
  $d v w $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x z $.
  $d y z $.
  rmcut082.1 $e |- 2 e. RR+ $.
  rmcut082.2 $e |- ( ( ( ( ph /\ ( x e. RR+ /\ ( x <_ y /\ x <_ 1 ) ) ) /\ z
    e. RR+ ) /\ z < ( x / 2 ) ) -> z e. RR+ ) $.
  rmcut082.3 $e |- ( ( ( ( ph /\ ( x e. RR+ /\ ( x <_ y /\ x <_ 1 ) ) ) /\ z
    e. RR+ ) /\ z < ( x / 2 ) ) -> ( x e. RR+ /\ ( x <_ y /\ x <_ 1 ) ) ) $.
  rmcut082.4 $e |- ( ( ( ( ph /\ ( x e. RR+ /\ ( x <_ y /\ x <_ 1 ) ) ) /\ z
    e. RR+ ) /\ z < ( x / 2 ) ) -> z e. RR ) $.
  rmcut082.5 $e |- ( ( ( ( ph /\ ( x e. RR+ /\ ( x <_ y /\ x <_ 1 ) ) ) /\ z
    e. RR+ ) /\ z < ( x / 2 ) ) -> x e. RR ) $.
  rmcut082.6 $e |- ( ( ( ( ph /\ ( x e. RR+ /\ ( x <_ y /\ x <_ 1 ) ) ) /\ z
    e. RR+ ) /\ z < ( x / 2 ) ) -> 2 e. RR+ ) $.
  rmcut082.7 $e |- ( ph -> B e. RR+ ) $.
  rmcut082.8 $e |- ( ( ph /\ ( x e. RR+ /\ ( x <_ y /\ x <_ 1 ) ) ) -> ( y e.
    RR+ /\ A. t e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) ( ( abs ` t ) <
    y -> ( abs ` ( ( v e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( (
    ( ( A ` v ) - ( A ` 0 ) ) / ( v ^ 2 ) ) - ( ( ( CC _D A ) ` 0 ) x. ( 1 / v
    ) ) ) ) ` t ) ) <_ ( B / ( abs ` t ) ) ) ) ) $.
  rmcut082.9 $e |- ( ( ( ( ph /\ ( x e. RR+ /\ ( x <_ y /\ x <_ 1 ) ) ) /\ z
    e. RR+ ) /\ z < ( x / 2 ) ) -> ( y e. RR+ /\ A. t e. ( ( 0 ( ball ` ( abs
    o. - ) ) 1 ) \ { 0 } ) ( ( abs ` t ) < y -> ( abs ` ( ( v e. ( ( 0 ( ball
    ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( A ` v ) - ( A ` 0 ) ) / ( v ^ 2
    ) ) - ( ( ( CC _D A ) ` 0 ) x. ( 1 / v ) ) ) ) ` t ) ) <_ ( B / ( abs ` t
    ) ) ) ) ) $.
  rmcut082.10 $e |- ( ph -> ( v e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    |-> ( ( ( ( A ` v ) - ( A ` 0 ) ) / ( v ^ 2 ) ) - ( ( ( CC _D A ) ` 0 ) x.
    ( 1 / v ) ) ) ) e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) -cn-> CC
    ) ) $.
  rmcut082.11 $e |- ( u = ( x / 2 ) -> ( ps <-> ( z < ( x / 2 ) -> ( abs ` ( (
    S. ( -u z [,] ( -u z + ( 2 x. z ) ) ) ( ( v e. ( ( 0 ( ball ` ( abs o. - )
    ) 1 ) \ { 0 } ) |-> ( ( ( ( A ` v ) - ( A ` 0 ) ) / ( v ^ 2 ) ) - ( ( ( CC
    _D A ) ` 0 ) x. ( 1 / v ) ) ) ) ` ( w + ( _i x. -u z ) ) ) _d w - S. ( -u
    z [,] ( -u z + ( 2 x. z ) ) ) ( ( v e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \
    { 0 } ) |-> ( ( ( ( A ` v ) - ( A ` 0 ) ) / ( v ^ 2 ) ) - ( ( ( CC _D A )
    ` 0 ) x. ( 1 / v ) ) ) ) ` ( w + ( _i x. ( -u z + ( 2 x. z ) ) ) ) ) _d w
    ) + ( _i x. ( S. ( -u z [,] ( -u z + ( 2 x. z ) ) ) ( ( v e. ( ( 0 ( ball
    ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( A ` v ) - ( A ` 0 ) ) / ( v ^ 2
    ) ) - ( ( ( CC _D A ) ` 0 ) x. ( 1 / v ) ) ) ) ` ( ( -u z + ( 2 x. z ) ) +
    ( _i x. w ) ) ) _d w - S. ( -u z [,] ( -u z + ( 2 x. z ) ) ) ( ( v e. ( (
    0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( A ` v ) - ( A ` 0 ) )
    / ( v ^ 2 ) ) - ( ( ( CC _D A ) ` 0 ) x. ( 1 / v ) ) ) ) ` ( -u z + ( _i
    x. w ) ) ) _d w ) ) ) ) <_ ( 8 x. B ) ) ) ) $.
  $( Shared derivation using syl2anc, rmws056, simprl, 2rp, rmwide054. $)
  rmcut082 $p |- ( ( ph /\ ( x e. RR+ /\ ( x <_ y /\ x <_ 1 ) ) ) -> E. u e.
    RR+ A. z e. RR+ ps ) $=
    wph vx cv crp wcel vx cv vy cv cle wbr vx cv c1 cle wbr wa wa wa vx cv c2
      cdiv co crp wcel vz cv vx cv c2 cdiv co clt wbr vw vz cv cneg vz cv cneg
      c2 vz cv cmul co caddc co cicc co vw cv ci vz cv cneg cmul co caddc co
      vv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vv cv cA cfv cc0 cA cfv
      cmin co vv cv c2 cexp co cdiv co cc0 cc cA cdv co cfv c1 vv cv cdiv co
      cmul co cmin co cmpt cfv citg vw vz cv cneg vz cv cneg c2 vz cv cmul co
      caddc co cicc co vw cv ci vz cv cneg c2 vz cv cmul co caddc co cmul co
      caddc co vv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vv cv cA cfv
      cc0 cA cfv cmin co vv cv c2 cexp co cdiv co cc0 cc cA cdv co cfv c1 vv
      cv cdiv co cmul co cmin co cmpt cfv citg cmin co ci vw vz cv cneg vz cv
      cneg c2 vz cv cmul co caddc co cicc co vz cv cneg c2 vz cv cmul co caddc
      co ci vw cv cmul co caddc co vv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vv cv cA cfv cc0 cA cfv cmin co vv cv c2 cexp co cdiv co cc0 cc cA
      cdv co cfv c1 vv cv cdiv co cmul co cmin co cmpt cfv citg vw vz cv cneg
      vz cv cneg c2 vz cv cmul co caddc co cicc co vz cv cneg ci vw cv cmul co
      caddc co vv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vv cv cA cfv
      cc0 cA cfv cmin co vv cv c2 cexp co cdiv co cc0 cc cA cdv co cfv c1 vv
      cv cdiv co cmul co cmin co cmpt cfv citg cmin co cmul co caddc co cabs
      cfv c8 cB cmul co cle wbr wi vz crp wral wps vz crp wral vu crp wrex wph
      vx cv crp wcel vx cv vy cv cle wbr vx cv c1 cle wbr wa wa wa vx cv c2
      wph vx cv crp wcel vx cv vy cv cle wbr vx cv c1 cle wbr wa simprl 2rp
      rmws056 wph vx cv crp wcel vx cv vy cv cle wbr vx cv c1 cle wbr wa wa wa
      vz cv vx cv c2 cdiv co clt wbr vw vz vv vy vt vx cA cB wph vx cv crp
      wcel vx cv vy cv cle wbr vx cv c1 cle wbr wa wa wa vz cv crp wcel wa vz
      cv vx cv c2 cdiv co clt wbr wa vz cv rmcut082.1 rmcut082.2 rmctrl086 wph
      vx cv crp wcel vx cv vy cv cle wbr vx cv c1 cle wbr wa wa wa vz cv crp
      wcel wa vz cv vx cv c2 cdiv co clt wbr wa vx cv crp wcel vx cv vy cv cle
      wbr vx cv c1 cle wbr wa rmcut082.3 simpld wph vx cv crp wcel vx cv vy cv
      cle wbr vx cv c1 cle wbr wa wa wa vz cv crp wcel wa vz cv vx cv c2 cdiv
      co clt wbr simpr wph vx cv crp wcel vx cv vy cv cle wbr vx cv c1 cle wbr
      wa wa wa vz cv crp wcel wa vz cv vx cv c2 cdiv co clt wbr wa vz cv vx cv
      c2 rmcut082.4 rmcut082.5 rmcut082.6 ltmuldiv2d wph vx cv crp wcel vx cv
      vy cv cle wbr vx cv c1 cle wbr wa wa wa vz cv crp wcel wa vz cv vx cv c2
      cdiv co clt wbr wa vx cv crp wcel vx cv vy cv cle wbr vx cv c1 cle wbr
      wa rmcut082.3 simprd wph cB crp wcel vx cv crp wcel vx cv vy cv cle wbr
      vx cv c1 cle wbr wa wa rmcut082.7 adantr wph vx cv crp wcel vx cv vy cv
      cle wbr vx cv c1 cle wbr wa wa wa vy cv crp wcel vt cv cabs cfv vy cv
      clt wbr vt cv vv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vv cv cA
      cfv cc0 cA cfv cmin co vv cv c2 cexp co cdiv co cc0 cc cA cdv co cfv c1
      vv cv cdiv co cmul co cmin co cmpt cfv cabs cfv cB vt cv cabs cfv cdiv
      co cle wbr wi vt cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa
      vz cv crp wcel rmcut082.8 adantr wph vx cv crp wcel vx cv vy cv cle wbr
      vx cv c1 cle wbr wa wa wa vz cv crp wcel wa vz cv vx cv c2 cdiv co clt
      wbr wa vy cv crp wcel vt cv cabs cfv vy cv clt wbr vt cv vv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif vv cv cA cfv cc0 cA cfv cmin co vv cv
      c2 cexp co cdiv co cc0 cc cA cdv co cfv c1 vv cv cdiv co cmul co cmin co
      cmpt cfv cabs cfv cB vt cv cabs cfv cdiv co cle wbr wi vt cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wral rmcut082.9 simpld wph vv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vv cv cA cfv cc0 cA cfv cmin co
      vv cv c2 cexp co cdiv co cc0 cc cA cdv co cfv c1 vv cv cdiv co cmul co
      cmin co cmpt cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc ccncf co
      wcel vx cv crp wcel vx cv vy cv cle wbr vx cv c1 cle wbr wa wa
      rmcut082.10 adantr rmwide054 wps vz crp wral vz cv vx cv c2 cdiv co clt
      wbr vw vz cv cneg vz cv cneg c2 vz cv cmul co caddc co cicc co vw cv ci
      vz cv cneg cmul co caddc co vv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vv cv cA cfv cc0 cA cfv cmin co vv cv c2 cexp co cdiv co cc0 cc cA
      cdv co cfv c1 vv cv cdiv co cmul co cmin co cmpt cfv citg vw vz cv cneg
      vz cv cneg c2 vz cv cmul co caddc co cicc co vw cv ci vz cv cneg c2 vz
      cv cmul co caddc co cmul co caddc co vv cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vv cv cA cfv cc0 cA cfv cmin co vv cv c2 cexp co cdiv co
      cc0 cc cA cdv co cfv c1 vv cv cdiv co cmul co cmin co cmpt cfv citg cmin
      co ci vw vz cv cneg vz cv cneg c2 vz cv cmul co caddc co cicc co vz cv
      cneg c2 vz cv cmul co caddc co ci vw cv cmul co caddc co vv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif vv cv cA cfv cc0 cA cfv cmin co vv cv
      c2 cexp co cdiv co cc0 cc cA cdv co cfv c1 vv cv cdiv co cmul co cmin co
      cmpt cfv citg vw vz cv cneg vz cv cneg c2 vz cv cmul co caddc co cicc co
      vz cv cneg ci vw cv cmul co caddc co vv cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vv cv cA cfv cc0 cA cfv cmin co vv cv c2 cexp co cdiv co
      cc0 cc cA cdv co cfv c1 vv cv cdiv co cmul co cmin co cmpt cfv citg cmin
      co cmul co caddc co cabs cfv c8 cB cmul co cle wbr wi vz crp wral vu vx
      cv c2 cdiv co crp vu cv vx cv c2 cdiv co wceq wps vz cv vx cv c2 cdiv co
      clt wbr vw vz cv cneg vz cv cneg c2 vz cv cmul co caddc co cicc co vw cv
      ci vz cv cneg cmul co caddc co vv cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif vv cv cA cfv cc0 cA cfv cmin co vv cv c2 cexp co cdiv co cc0 cc
      cA cdv co cfv c1 vv cv cdiv co cmul co cmin co cmpt cfv citg vw vz cv
      cneg vz cv cneg c2 vz cv cmul co caddc co cicc co vw cv ci vz cv cneg c2
      vz cv cmul co caddc co cmul co caddc co vv cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif vv cv cA cfv cc0 cA cfv cmin co vv cv c2 cexp co cdiv co
      cc0 cc cA cdv co cfv c1 vv cv cdiv co cmul co cmin co cmpt cfv citg cmin
      co ci vw vz cv cneg vz cv cneg c2 vz cv cmul co caddc co cicc co vz cv
      cneg c2 vz cv cmul co caddc co ci vw cv cmul co caddc co vv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif vv cv cA cfv cc0 cA cfv cmin co vv cv
      c2 cexp co cdiv co cc0 cc cA cdv co cfv c1 vv cv cdiv co cmul co cmin co
      cmpt cfv citg vw vz cv cneg vz cv cneg c2 vz cv cmul co caddc co cicc co
      vz cv cneg ci vw cv cmul co caddc co vv cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vv cv cA cfv cc0 cA cfv cmin co vv cv c2 cexp co cdiv co
      cc0 cc cA cdv co cfv c1 vv cv cdiv co cmul co cmin co cmpt cfv citg cmin
      co cmul co caddc co cabs cfv c8 cB cmul co cle wbr wi vz crp rmcut082.11
      ralbidv rspcev syl2anc $.
$}


${
  $d x j t d e r g $.
  $d x F $.
  $d x T $.
  $d j F $.
  $d j T $.
  $d t F $.
  $d t T $.
  $d d F $.
  $d d T $.
  $d e F $.
  $d e T $.
  $d r F $.
  $d r T $.
  $d g F $.
  $d g T $.
  rmanwcirc.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmanwcirc.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F )
    ) $.
  rmanwcirc.3 $e |- ( ph -> T e. RR+ ) $.
  $( The regularized Cauchy integral around every sufficiently small centered
    square is at most eight times the prescribed tolerance. $)
  rmanwcirc $p |- ( ph -> E. e e. RR+ A. r e. RR+ ( r < e -> ( abs ` ( ( S. (
    -u r [,] ( -u r + ( 2 x. r ) ) ) ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) \ { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D
    F ) ` 0 ) x. ( 1 / x ) ) ) ) ` ( t + ( _i x. -u r ) ) ) _d t - S. ( -u r
    [,] ( -u r + ( 2 x. r ) ) ) ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ {
    0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) `
    0 ) x. ( 1 / x ) ) ) ) ` ( t + ( _i x. ( -u r + ( 2 x. r ) ) ) ) ) _d t )
    + ( _i x. ( S. ( -u r [,] ( -u r + ( 2 x. r ) ) ) ( ( x e. ( ( 0 ( ball `
    ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 )
    ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) ` ( ( -u r + ( 2 x. r ) ) + (
    _i x. t ) ) ) _d t - S. ( -u r [,] ( -u r + ( 2 x. r ) ) ) ( ( x e. ( ( 0
    ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) /
    ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) ` ( -u r + ( _i x.
    t ) ) ) _d t ) ) ) ) <_ ( 8 x. T ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl
      cfv co cc cF cdv co cdm wss cT crp wcel vr cv ve cv clt wbr vt vr cv
      cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vt cv ci vr cv cneg
      cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv
      cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv
      c1 vx cv cdiv co cmul co cmin co cmpt cfv citg vt vr cv cneg vr cv cneg
      c2 vr cv cmul co caddc co cicc co vt cv ci vr cv cneg c2 vr cv cmul co
      caddc co cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF
      cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv citg cmin co ci vt
      vr cv cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vr cv cneg c2 vr
      cv cmul co caddc co ci vt cv cmul co caddc co vx cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv
      citg vt vr cv cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vr cv
      cneg ci vt cv cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc
      cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv citg cmin co
      cmul co caddc co cabs cfv c8 cT cmul co cle wbr wi vr crp wral ve crp
      wrex rmanwcirc.1 rmanwcirc.2 rmanwcirc.3 cc0 c1 cabs cmin ccom cbl cfv
      co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp
      wcel w3a vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv
      cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wral vr cv ve cv clt wbr vt vr cv cneg vr cv
      cneg c2 vr cv cmul co caddc co cicc co vt cv ci vr cv cneg cmul co caddc
      co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF
      cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv
      co cmul co cmin co cmpt cfv citg vt vr cv cneg vr cv cneg c2 vr cv cmul
      co caddc co cicc co vt cv ci vr cv cneg c2 vr cv cmul co caddc co cmul
      co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF
      cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1
      vx cv cdiv co cmul co cmin co cmpt cfv citg cmin co ci vt vr cv cneg vr
      cv cneg c2 vr cv cmul co caddc co cicc co vr cv cneg c2 vr cv cmul co
      caddc co ci vt cv cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co
      cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv citg vt
      vr cv cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vr cv cneg ci vt
      cv cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx
      cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co
      cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv citg cmin co cmul co caddc
      co cabs cfv c8 cT cmul co cle wbr wi vr crp wral ve crp wrex vd crp cc0
      c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co
      cc cF cdv co cdm wss cT crp wcel w3a vx cT vj cF vd cc0 c1 cabs cmin
      ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co
      cdm wss cT crp wcel simp1 cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0
      c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel simp2 cc0
      c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co
      cc cF cdv co cdm wss cT crp wcel simp3 rmanwsmall cc0 c1 cabs cmin ccom
      cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm
      wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv
      cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co
      cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi
      vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vg cv vd cv
      cle wbr vg cv c1 cle wbr wa vr cv ve cv clt wbr vt vr cv cneg vr cv cneg
      c2 vr cv cmul co caddc co cicc co vt cv ci vr cv cneg cmul co caddc co
      vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv
      cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co
      cmul co cmin co cmpt cfv citg vt vr cv cneg vr cv cneg c2 vr cv cmul co
      caddc co cicc co vt cv ci vr cv cneg c2 vr cv cmul co caddc co cmul co
      caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx
      cv cdiv co cmul co cmin co cmpt cfv citg cmin co ci vt vr cv cneg vr cv
      cneg c2 vr cv cmul co caddc co cicc co vr cv cneg c2 vr cv cmul co caddc
      co ci vt cv cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF
      cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv citg vt vr cv cneg
      vr cv cneg c2 vr cv cmul co caddc co cicc co vr cv cneg ci vt cv cmul co
      caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx
      cv cdiv co cmul co cmin co cmpt cfv citg cmin co cmul co caddc co cabs
      cfv c8 cT cmul co cle wbr wi vr crp wral ve crp wrex vg crp cc0 c1 cabs
      cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv
      co cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr
      vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0
      cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv
      cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle
      wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vd cv
      c1 vg cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom
      cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vj cv
      cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF
      cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv
      cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wral simprl c1 crp wcel cc0 c1 cabs cmin ccom cbl cfv co cc cF wf
      cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vd
      cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv
      cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wral wa wa 1rp a1i rmanmin cc0 c1 cabs cmin ccom
      cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm
      wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv
      cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co
      cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi
      vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vr cv ve cv
      clt wbr vt vr cv cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vt cv
      ci vr cv cneg cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc
      cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv citg vt vr cv
      cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vt cv ci vr cv cneg c2
      vr cv cmul co caddc co cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co
      cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv citg cmin
      co ci vt vr cv cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vr cv
      cneg c2 vr cv cmul co caddc co ci vt cv cmul co caddc co vx cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv
      c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co
      cmpt cfv citg vt vr cv cneg vr cv cneg c2 vr cv cmul co caddc co cicc co
      vr cv cneg ci vt cv cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co
      cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv citg cmin
      co cmul co caddc co cabs cfv c8 cT cmul co cle wbr wi vg vd vr vt vx ve
      vj cF cT 2rp cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin
      ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vj
      cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc
      cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj
      cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif wral wa wa vg cv crp wcel vg cv vd cv cle wbr vg cv c1 cle wbr
      wa wa wa vr cv crp wcel wa vr cv crp wcel vr cv vg cv c2 cdiv co clt wbr
      cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv
      co cc cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd
      cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv
      cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv
      c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv
      cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral
      wa wa vg cv crp wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa wa vr cv
      crp wcel simpr adantr cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1
      cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vd cv crp
      wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co
      cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv
      cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif wral wa wa vg cv crp wcel vg cv vd cv cle wbr vg cv c1 cle
      wbr wa wa wa vr cv crp wcel wa vg cv crp wcel vg cv vd cv cle wbr vg cv
      c1 cle wbr wa wa vr cv vg cv c2 cdiv co clt wbr cc0 c1 cabs cmin ccom
      cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm
      wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv
      cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co
      cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi
      vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vg cv crp
      wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa wa vg cv crp wcel vg cv
      vd cv cle wbr vg cv c1 cle wbr wa wa vr cv crp wcel cc0 c1 cabs cmin
      ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co
      cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj
      cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF
      cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv
      co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr
      wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vg cv crp
      wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa simpr adantr adantr cc0
      c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co
      cc cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv
      clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF
      cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1
      vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv
      co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa
      wa vg cv crp wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa wa vr cv
      crp wcel wa vr cv vg cv c2 cdiv co clt wbr wa vr cv cc0 c1 cabs cmin
      ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co
      cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj
      cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF
      cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv
      co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr
      wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vg cv crp
      wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa wa vr cv crp wcel wa vr
      cv crp wcel vr cv vg cv c2 cdiv co clt wbr cc0 c1 cabs cmin ccom cbl cfv
      co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp
      wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co
      vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co
      cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vg cv crp wcel vg cv
      vd cv cle wbr vg cv c1 cle wbr wa wa wa vr cv crp wcel simpr adantr
      rpred cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom
      cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vj cv
      cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF
      cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv
      cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wral wa wa vg cv crp wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa
      wa wa vr cv crp wcel wa vr cv vg cv c2 cdiv co clt wbr wa vg cv cc0 c1
      cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc
      cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv
      clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF
      cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1
      vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv
      co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa
      wa vg cv crp wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa wa vr cv
      crp wcel wa vr cv vg cv c2 cdiv co clt wbr wa vg cv crp wcel vg cv vd cv
      cle wbr vg cv c1 cle wbr wa cc0 c1 cabs cmin ccom cbl cfv co cc cF wf
      cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vd
      cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv
      cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wral wa wa vg cv crp wcel vg cv vd cv cle wbr vg
      cv c1 cle wbr wa wa wa vr cv crp wcel wa vg cv crp wcel vg cv vd cv cle
      wbr vg cv c1 cle wbr wa wa vr cv vg cv c2 cdiv co clt wbr cc0 c1 cabs
      cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv
      co cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr
      vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0
      cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv
      cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle
      wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vg cv
      crp wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa wa vg cv crp wcel vg
      cv vd cv cle wbr vg cv c1 cle wbr wa wa vr cv crp wcel cc0 c1 cabs cmin
      ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co
      cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj
      cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF
      cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv
      co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr
      wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vg cv crp
      wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa simpr adantr adantr
      simpld rpred c2 crp wcel cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0
      c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vd cv
      crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv
      cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wral wa wa vg cv crp wcel vg cv vd cv cle wbr vg
      cv c1 cle wbr wa wa wa vr cv crp wcel wa vr cv vg cv c2 cdiv co clt wbr
      wa 2rp a1i cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin
      ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a cT crp wcel vd cv
      crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv
      cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wral wa cc0 c1 cabs cmin ccom cbl cfv co cc cF
      wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel
      simp3 adantr cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin
      ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vj
      cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc
      cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj
      cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif wral wa wa vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv
      cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co
      cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi
      vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa vg cv crp wcel
      vg cv vd cv cle wbr vg cv c1 cle wbr wa wa cc0 c1 cabs cmin ccom cbl cfv
      co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp
      wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co
      vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co
      cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wral wa simpr adantr cc0 c1 cabs
      cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv
      co cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr
      vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0
      cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv
      cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle
      wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vg cv
      crp wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa wa vr cv crp wcel wa
      vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2
      cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co
      cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wral wa vr cv vg cv c2 cdiv co clt wbr
      cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv
      co cc cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd
      cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv
      cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv
      c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv
      cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral
      wa wa vg cv crp wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa wa vd cv
      crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv
      cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wral wa vr cv crp wcel cc0 c1 cabs cmin ccom cbl
      cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT
      crp wcel w3a vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co
      vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co
      cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vd cv crp wcel vj cv
      cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF
      cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv
      cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wral wa vg cv crp wcel vg cv vd cv cle wbr vg cv c1 cle wbr wa wa
      cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv
      co cc cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vj cv cabs cfv vd
      cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv
      cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv
      c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv
      cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral
      wa simpr adantr adantr adantr cc0 c1 cabs cmin ccom cbl cfv co cc cF wf
      cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vx
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv
      cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co
      cmul co cmin co cmpt cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc
      ccncf co wcel vd cv crp wcel vj cv cabs cfv vd cv clt wbr vj cv vx cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin
      co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul
      co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr wi vj cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa cc0 c1 cabs cmin ccom
      cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm
      wss cT crp wcel w3a vx cF cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0
      c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel simp1 cc0
      c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co
      cc cF cdv co cdm wss cT crp wcel simp2 rmmbwcn adantr ve cv vg cv c2
      cdiv co wceq vr cv ve cv clt wbr vr cv vg cv c2 cdiv co clt wbr vt vr cv
      cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vt cv ci vr cv cneg
      cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv
      cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv
      c1 vx cv cdiv co cmul co cmin co cmpt cfv citg vt vr cv cneg vr cv cneg
      c2 vr cv cmul co caddc co cicc co vt cv ci vr cv cneg c2 vr cv cmul co
      caddc co cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF
      cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv citg cmin co ci vt
      vr cv cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vr cv cneg c2 vr
      cv cmul co caddc co ci vt cv cmul co caddc co vx cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co
      cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv
      citg vt vr cv cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vr cv
      cneg ci vt cv cmul co caddc co vx cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc
      cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv citg cmin co
      cmul co caddc co cabs cfv c8 cT cmul co cle wbr ve cv vg cv c2 cdiv co
      vr cv clt breq2 imbi1d rmcut082 rexlimddv rexlimddv syl3anc $.
$}
