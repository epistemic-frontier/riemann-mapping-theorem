  $( The Cauchy kernel is continuous on the punctured complex plane. $)
  rmmbkcn $p |- ( x e. ( CC \ { 0 } ) |-> ( 1 / x ) ) e. ( ( CC \ { 0 } )
    -cn-> CC ) $=
    wtru vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cc cc0 csn cdif cc ccncf co
      wcel tru wtru vx c1 vx cv cc cc0 csn cdif wtru vx cc cc0 csn cdif c1 cc
      cc cc0 csn cdif cc wss wtru cc cc0 csn difss a1i wtru 1cnd wtru cc ssidd
      constcncfg wtru vx cc cc0 csn cdif cc cc0 csn cdif wtru cc cc0 csn cdif
      ssidd cc cc0 csn cdif cc wss wtru cc cc0 csn difss a1i idcncfg divcncf
      ax-mp $.
${
  rmmbkside.1 $e |- ( ph -> R e. RR+ ) $.
  $( The side length of the centered square is positive. $)
  rmmbklen $p |- ( ph -> ( 2 x. R ) e. RR+ ) $=
    wph c2 cR c2 crp wcel wph 2rp a1i rmmbkside.1 rpmulcld $.
  $( The endpoints differ by the side length. $)
  rmmbkdiff $p |- ( ph -> ( R - -u R ) = ( 2 x. R ) ) $=
    wph cR cR cneg cmin co cR cR caddc co c2 cR cmul co wph cR cR wph cR
      rmmbkside.1 rpcnd wph cR rmmbkside.1 rpcnd subnegd wph cR wph cR
      rmmbkside.1 rpcnd 2timesd eqtr4d $.
  $( The far endpoint is the radius. $)
  rmmbkend $p |- ( ph -> ( -u R + ( 2 x. R ) ) = R ) $=
    wph cR cR cneg cmin co c2 cR cmul co wceq cR cneg c2 cR cmul co caddc co
      cR wceq wph cR rmmbkside.1 rmmbkdiff wph cR cR cneg c2 cR cmul co wph cR
      rmmbkside.1 rpcnd wph cR wph cR rmmbkside.1 rpcnd negcld wph c2 cR cmul
      co wph cR rmmbkside.1 rmmbklen rpcnd subaddd mpbid $.
  $( Both coordinates vary in the closed interval from minus R to R. $)
  rmmbkint $p |- ( ph -> ( -u R [,] ( -u R + ( 2 x. R ) ) ) = ( -u R [,] R ) )
    $=
    wph cR cneg c2 cR cmul co caddc co cR cR cneg cicc wph cR rmmbkside.1
      rmmbkend oveq2d $.
  $( A square parameter is real. $)
  rmmbkiss $p |- ( ph -> ( -u R [,] ( -u R + ( 2 x. R ) ) ) C_ RR ) $=
    wph cR cneg cr wcel cR cneg c2 cR cmul co caddc co cr wcel cR cneg cR cneg
      c2 cR cmul co caddc co cicc co cr wss wph cR wph cR rmmbkside.1 rpred
      renegcld wph cR cneg c2 cR cmul co caddc co cR cr wph cR rmmbkside.1
      rmmbkend wph cR rmmbkside.1 rpred eqeltrd cR cneg cR cneg c2 cR cmul co
      caddc co iccssre syl2anc $.
  $( The length of the edge interval equals the difference of its endpoints.
    $)
  rmmbkvol $p |- ( ph -> ( vol ` ( -u R [,] ( -u R + ( 2 x. R ) ) ) ) = ( ( -u
    R + ( 2 x. R ) ) - -u R ) ) $=
    wph cR cneg cr wcel cR cneg c2 cR cmul co caddc co cr wcel cR cneg cR cneg
      c2 cR cmul co caddc co cle wbr cR cneg cR cneg c2 cR cmul co caddc co
      cicc co cvol cfv cR cneg c2 cR cmul co caddc co cR cneg cmin co wceq wph
      cR wph cR rmmbkside.1 rpred renegcld wph cR cneg c2 cR cmul co caddc co
      cR cr wph cR rmmbkside.1 rmmbkend wph cR rmmbkside.1 rpred eqeltrd wph
      cR cneg cR cneg c2 cR cmul co caddc co wph cR wph cR rmmbkside.1 rpred
      renegcld wph cR cneg c2 cR cmul co caddc co cR cr wph cR rmmbkside.1
      rmmbkend wph cR rmmbkside.1 rpred eqeltrd wph cR cneg c2 cR cmul co wph
      cR wph cR rmmbkside.1 rpred renegcld wph cR rmmbkside.1 rmmbklen
      ltaddrpd ltled cR cneg cR cneg c2 cR cmul co caddc co volicc syl3anc $.
  $( The measure of the integration interval is twice the radius. $)
  rmmbkvol2 $p |- ( ph -> ( vol ` ( -u R [,] ( -u R + ( 2 x. R ) ) ) ) = ( 2
    x. R ) ) $=
    wph cR cneg cR cneg c2 cR cmul co caddc co cicc co cvol cfv cR cneg c2 cR
      cmul co caddc co cR cneg cmin co cR cR cneg cmin co c2 cR cmul co wph cR
      rmmbkside.1 rmmbkvol wph cR cneg c2 cR cmul co caddc co cR cR cneg cmin
      wph cR rmmbkside.1 rmmbkend oveq1d wph cR rmmbkside.1 rmmbkdiff 3eqtrd
      $.
$}

${
  $d t ph $.
  $d x R $.
  $d t R $.
  $d t x $.
  rmmbkedge.1 $e |- ( ph -> R e. RR+ ) $.
  $( This entire edge avoids the pole, including its endpoints. $)
  rmmbke1 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( t + ( _i
    x. -u R ) ) e. ( CC \ { 0 } ) ) $=
    wph vt cv ci cR cneg cmul co caddc co cc cc0 csn cdif wcel vt cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wph vt cv cR cneg cR cneg c2 cR cmul
      co caddc co cicc co wcel wa vt cv ci cR cneg cmul co caddc co vt cv ci
      cR cneg cmul co caddc co cc cc0 csn cdif wph vt cv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel wa vt cv ci cR cneg cmul co caddc co eqidd
      wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR vt
      cv wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co
      wcel rmmbkedge.1 adantr wph cR cneg cR cneg c2 cR cmul co caddc co cicc
      co cr vt cv wph cR rmmbkedge.1 rmmbkiss sselda rmmbkp1 eqeltrd ralrimiva
      $.
  $( Continuity along this edge implies integrability. $)
  rmmbke1b $p |- ( ph -> ( t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) |-> ( ( x
    e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( t + ( _i x. -u R ) ) ) ) e. L^1 ) $=
    wph vt cc cc0 csn cdif c2 cR cmul co vx cc cc0 csn cdif c1 vx cv cdiv co
      cmpt cR cneg cR cneg wph cR wph cR rmmbkedge.1 rpred renegcld wph cR wph
      cR rmmbkedge.1 rpred renegcld wph cR rmmbkedge.1 rmmbklen vx cc cc0 csn
      cdif c1 vx cv cdiv co cmpt cc cc0 csn cdif cc ccncf co wcel wph vx
      rmmbkcn a1i wph vt cR rmmbkedge.1 rmmbke1 rmexpathh $.
  $( The integral along this edge is a complex number. $)
  rmmbke1c $p |- ( ph -> S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( x e. ( CC \
    { 0 } ) |-> ( 1 / x ) ) ` ( t + ( _i x. -u R ) ) ) _d t e. CC ) $=
    wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR cneg
      cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cc wph vt
      cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa vx vt cv ci cR
      cneg cmul co caddc co wph vt cv ci cR cneg cmul co caddc co cc cc0 csn
      cdif wcel vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cR
      rmmbkedge.1 rmmbke1 r19.21bi rmmbkercl wph vx vt cR rmmbkedge.1 rmmbke1b
      itgcl $.
  $( The common real profile of the four sides is integrable, by its equality
    with the imaginary part on the bottom side. $)
  rmmbkibl $p |- ( ph -> ( t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) |-> ( R / (
    ( t ^ 2 ) + ( R ^ 2 ) ) ) ) e. L^1 ) $=
    wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR cneg
      cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cim cfv
      cmpt vt cR cneg cR cneg c2 cR cmul co caddc co cicc co cR vt cv c2 cexp
      co cR c2 cexp co caddc co cdiv co cmpt cibl wph vt cR cneg cR cneg c2 cR
      cmul co caddc co cicc co vt cv ci cR cneg cmul co caddc co vx cc cc0 csn
      cdif c1 vx cv cdiv co cmpt cfv cim cfv cR vt cv c2 cexp co cR c2 cexp co
      caddc co cdiv co wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel wa vt cv ci cR cneg cmul co caddc co vx cc cc0 csn cdif c1 vx cv
      cdiv co cmpt cfv cim cfv vt cv ci cR cneg cmul co caddc co vx cc cc0 csn
      cdif c1 vx cv cdiv co cmpt cfv cim cfv cR vt cv c2 cexp co cR c2 cexp co
      caddc co cdiv co wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel wa vt cv ci cR cneg cmul co caddc co vx cc cc0 csn cdif c1 vx cv
      cdiv co cmpt cfv vt cv ci cR cneg cmul co caddc co vx cc cc0 csn cdif c1
      vx cv cdiv co cmpt cfv cim wph vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel wa vt cv ci cR cneg cmul co caddc co vt cv ci cR cneg
      cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt wph vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa vt cv ci cR cneg
      cmul co caddc co eqidd fveq2d fveq2d wph vt cv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel wa vx cR vt cv wph cR crp wcel vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmmbkedge.1 adantr wph
      cR cneg cR cneg c2 cR cmul co caddc co cicc co cr vt cv wph cR
      rmmbkedge.1 rmmbkiss sselda rmmbkp1v eqtrd mpteq2dva wph vt cR cneg cR
      cneg c2 cR cmul co caddc co cicc co vt cv ci cR cneg cmul co caddc co vx
      cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre cfv cmpt cibl wcel vt cR
      cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR cneg cmul co
      caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cim cfv cmpt cibl
      wcel wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR
      cneg cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cmpt
      cibl wcel vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR
      cneg cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre
      cfv cmpt cibl wcel vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt
      cv ci cR cneg cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt
      cfv cim cfv cmpt cibl wcel wa wph vx vt cR rmmbkedge.1 rmmbke1b wph vt
      cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR cneg cmul co
      caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv wph vt cv cR cneg
      cR cneg c2 cR cmul co caddc co cicc co wcel wa vx vt cv ci cR cneg cmul
      co caddc co wph vt cv ci cR cneg cmul co caddc co cc cc0 csn cdif wcel
      vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cR rmmbkedge.1
      rmmbke1 r19.21bi rmmbkercl iblcn mpbid simprd eqeltrrd $.
  $( The relevant component of this edge integral is the integral of the
    signed common profile. $)
  rmmbke1p $p |- ( ph -> ( Im ` S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( x e.
    ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( t + ( _i x. -u R ) ) ) _d t ) = S. ( -u
    R [,] ( -u R + ( 2 x. R ) ) ) ( R / ( ( t ^ 2 ) + ( R ^ 2 ) ) ) _d t ) $=
    wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR cneg
      cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv citg cim
      cfv vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR cneg
      cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cim cfv
      citg vt cR cneg cR cneg c2 cR cmul co caddc co cicc co cR vt cv c2 cexp
      co cR c2 cexp co caddc co cdiv co citg wph vt cR cneg cR cneg c2 cR cmul
      co caddc co cicc co vt cv ci cR cneg cmul co caddc co vx cc cc0 csn cdif
      c1 vx cv cdiv co cmpt cfv cc wph vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel wa vx vt cv ci cR cneg cmul co caddc co wph vt cv
      ci cR cneg cmul co caddc co cc cc0 csn cdif wcel vt cR cneg cR cneg c2
      cR cmul co caddc co cicc co wph vt cR rmmbkedge.1 rmmbke1 r19.21bi
      rmmbkercl wph vx vt cR rmmbkedge.1 rmmbke1b itgim wph vt cR cneg cR cneg
      c2 cR cmul co caddc co cicc co vt cv ci cR cneg cmul co caddc co vx cc
      cc0 csn cdif c1 vx cv cdiv co cmpt cfv cim cfv cR vt cv c2 cexp co cR c2
      cexp co caddc co cdiv co wph vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel wa vt cv ci cR cneg cmul co caddc co vx cc cc0 csn cdif
      c1 vx cv cdiv co cmpt cfv cim cfv vt cv ci cR cneg cmul co caddc co vx
      cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cim cfv cR vt cv c2 cexp co cR
      c2 cexp co caddc co cdiv co wph vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel wa vt cv ci cR cneg cmul co caddc co vx cc cc0 csn
      cdif c1 vx cv cdiv co cmpt cfv vt cv ci cR cneg cmul co caddc co vx cc
      cc0 csn cdif c1 vx cv cdiv co cmpt cfv cim wph vt cv cR cneg cR cneg c2
      cR cmul co caddc co cicc co wcel wa vt cv ci cR cneg cmul co caddc co vt
      cv ci cR cneg cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt
      wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa vt cv
      ci cR cneg cmul co caddc co eqidd fveq2d fveq2d wph vt cv cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel wa vx cR vt cv wph cR crp wcel
      vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmmbkedge.1
      adantr wph cR cneg cR cneg c2 cR cmul co caddc co cicc co cr vt cv wph
      cR rmmbkedge.1 rmmbkiss sselda rmmbkp1v eqtrd itgeq2dv eqtrd $.
  $( This entire edge avoids the pole, including its endpoints. $)
  rmmbke2 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( t + ( _i
    x. ( -u R + ( 2 x. R ) ) ) ) e. ( CC \ { 0 } ) ) $=
    wph vt cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co cc cc0 csn
      cdif wcel vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa vt cv ci cR cneg c2
      cR cmul co caddc co cmul co caddc co vt cv ci cR cmul co caddc co cc cc0
      csn cdif wph vt cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co vt
      cv ci cR cmul co caddc co wceq vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel wph ci cR cneg c2 cR cmul co caddc co cmul co ci cR cmul
      co vt cv caddc wph cR cneg c2 cR cmul co caddc co cR ci cmul wph cR
      rmmbkedge.1 rmmbkend oveq2d oveq2d adantr wph vt cv cR cneg cR cneg c2
      cR cmul co caddc co cicc co wcel wa cR vt cv wph cR crp wcel vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmmbkedge.1 adantr wph
      cR cneg cR cneg c2 cR cmul co caddc co cicc co cr vt cv wph cR
      rmmbkedge.1 rmmbkiss sselda rmmbkp2 eqeltrd ralrimiva $.
  $( Continuity along this edge implies integrability. $)
  rmmbke2b $p |- ( ph -> ( t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) |-> ( ( x
    e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( t + ( _i x. ( -u R + ( 2 x. R ) ) )
    ) ) ) e. L^1 ) $=
    wph vt cc cc0 csn cdif c2 cR cmul co vx cc cc0 csn cdif c1 vx cv cdiv co
      cmpt cR cneg cR cneg c2 cR cmul co caddc co wph cR wph cR rmmbkedge.1
      rpred renegcld wph cR cneg c2 cR cmul co caddc co cR cr wph cR
      rmmbkedge.1 rmmbkend wph cR rmmbkedge.1 rpred eqeltrd wph cR rmmbkedge.1
      rmmbklen vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cc cc0 csn cdif cc
      ccncf co wcel wph vx rmmbkcn a1i wph vt cR rmmbkedge.1 rmmbke2 rmexpathh
      $.
  $( The integral along this edge is a complex number. $)
  rmmbke2c $p |- ( ph -> S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( x e. ( CC \
    { 0 } ) |-> ( 1 / x ) ) ` ( t + ( _i x. ( -u R + ( 2 x. R ) ) ) ) ) _d t
    e. CC ) $=
    wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR cneg c2
      cR cmul co caddc co cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co
      cmpt cfv cc wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co
      wcel wa vx vt cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co wph
      vt cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co cc cc0 csn cdif
      wcel vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cR
      rmmbkedge.1 rmmbke2 r19.21bi rmmbkercl wph vx vt cR rmmbkedge.1 rmmbke2b
      itgcl $.
  $( The relevant component of this edge integral is the integral of the
    signed common profile. $)
  rmmbke2p $p |- ( ph -> ( Im ` S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( x e.
    ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( t + ( _i x. ( -u R + ( 2 x. R ) ) ) ) )
    _d t ) = S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) -u ( R / ( ( t ^ 2 ) + ( R
    ^ 2 ) ) ) _d t ) $=
    wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv ci cR cneg c2
      cR cmul co caddc co cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co
      cmpt cfv citg cim cfv vt cR cneg cR cneg c2 cR cmul co caddc co cicc co
      vt cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co vx cc cc0 csn
      cdif c1 vx cv cdiv co cmpt cfv cim cfv citg vt cR cneg cR cneg c2 cR
      cmul co caddc co cicc co cR vt cv c2 cexp co cR c2 cexp co caddc co cdiv
      co cneg citg wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt cv
      ci cR cneg c2 cR cmul co caddc co cmul co caddc co vx cc cc0 csn cdif c1
      vx cv cdiv co cmpt cfv cc wph vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel wa vx vt cv ci cR cneg c2 cR cmul co caddc co cmul co
      caddc co wph vt cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co cc
      cc0 csn cdif wcel vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph
      vt cR rmmbkedge.1 rmmbke2 r19.21bi rmmbkercl wph vx vt cR rmmbkedge.1
      rmmbke2b itgim wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co vt
      cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co vx cc cc0 csn cdif
      c1 vx cv cdiv co cmpt cfv cim cfv cR vt cv c2 cexp co cR c2 cexp co
      caddc co cdiv co cneg wph vt cv cR cneg cR cneg c2 cR cmul co caddc co
      cicc co wcel wa vt cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co
      vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cim cfv vt cv ci cR cmul co
      caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cim cfv cR vt cv
      c2 cexp co cR c2 cexp co caddc co cdiv co cneg wph vt cv cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wcel wa vt cv ci cR cneg c2 cR cmul co
      caddc co cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv
      vt cv ci cR cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt
      cfv cim wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa
      vt cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co vt cv ci cR
      cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt wph vt cv ci
      cR cneg c2 cR cmul co caddc co cmul co caddc co vt cv ci cR cmul co
      caddc co wceq vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      wph ci cR cneg c2 cR cmul co caddc co cmul co ci cR cmul co vt cv caddc
      wph cR cneg c2 cR cmul co caddc co cR ci cmul wph cR rmmbkedge.1
      rmmbkend oveq2d oveq2d adantr fveq2d fveq2d wph vt cv cR cneg cR cneg c2
      cR cmul co caddc co cicc co wcel wa vx cR vt cv wph cR crp wcel vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmmbkedge.1 adantr wph
      cR cneg cR cneg c2 cR cmul co caddc co cicc co cr vt cv wph cR
      rmmbkedge.1 rmmbkiss sselda rmmbkp2v eqtrd itgeq2dv eqtrd $.
  $( This entire edge avoids the pole, including its endpoints. $)
  rmmbke3 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( -u R +
    ( 2 x. R ) ) + ( _i x. t ) ) e. ( CC \ { 0 } ) ) $=
    wph cR cneg c2 cR cmul co caddc co ci vt cv cmul co caddc co cc cc0 csn
      cdif wcel vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR cneg c2 cR cmul
      co caddc co ci vt cv cmul co caddc co cR ci vt cv cmul co caddc co cc
      cc0 csn cdif wph cR cneg c2 cR cmul co caddc co ci vt cv cmul co caddc
      co cR ci vt cv cmul co caddc co wceq vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel wph cR cneg c2 cR cmul co caddc co cR ci vt cv
      cmul co caddc wph cR rmmbkedge.1 rmmbkend oveq1d adantr wph vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR vt cv wph cR crp
      wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      rmmbkedge.1 adantr wph cR cneg cR cneg c2 cR cmul co caddc co cicc co cr
      vt cv wph cR rmmbkedge.1 rmmbkiss sselda rmmbkp3 eqeltrd ralrimiva $.
  $( Continuity along this edge implies integrability. $)
  rmmbke3b $p |- ( ph -> ( t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) |-> ( ( x
    e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( ( -u R + ( 2 x. R ) ) + ( _i x. t )
    ) ) ) e. L^1 ) $=
    wph vt cc cc0 csn cdif c2 cR cmul co vx cc cc0 csn cdif c1 vx cv cdiv co
      cmpt cR cneg c2 cR cmul co caddc co cR cneg wph cR cneg c2 cR cmul co
      caddc co cR cr wph cR rmmbkedge.1 rmmbkend wph cR rmmbkedge.1 rpred
      eqeltrd wph cR wph cR rmmbkedge.1 rpred renegcld wph cR rmmbkedge.1
      rmmbklen vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cc cc0 csn cdif cc
      ccncf co wcel wph vx rmmbkcn a1i wph vt cR rmmbkedge.1 rmmbke3 rmexpathv
      $.
  $( The integral along this edge is a complex number. $)
  rmmbke3c $p |- ( ph -> S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( x e. ( CC \
    { 0 } ) |-> ( 1 / x ) ) ` ( ( -u R + ( 2 x. R ) ) + ( _i x. t ) ) ) _d t
    e. CC ) $=
    wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co cR cneg c2 cR cmul
      co caddc co ci vt cv cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv
      co cmpt cfv cc wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co
      wcel wa vx cR cneg c2 cR cmul co caddc co ci vt cv cmul co caddc co wph
      cR cneg c2 cR cmul co caddc co ci vt cv cmul co caddc co cc cc0 csn cdif
      wcel vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cR
      rmmbkedge.1 rmmbke3 r19.21bi rmmbkercl wph vx vt cR rmmbkedge.1 rmmbke3b
      itgcl $.
  $( The relevant component of this edge integral is the integral of the
    signed common profile. $)
  rmmbke3p $p |- ( ph -> ( Re ` S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( x e.
    ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( ( -u R + ( 2 x. R ) ) + ( _i x. t ) ) )
    _d t ) = S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( R / ( ( t ^ 2 ) + ( R ^ 2
    ) ) ) _d t ) $=
    wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co cR cneg c2 cR cmul
      co caddc co ci vt cv cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv
      co cmpt cfv citg cre cfv vt cR cneg cR cneg c2 cR cmul co caddc co cicc
      co cR cneg c2 cR cmul co caddc co ci vt cv cmul co caddc co vx cc cc0
      csn cdif c1 vx cv cdiv co cmpt cfv cre cfv citg vt cR cneg cR cneg c2 cR
      cmul co caddc co cicc co cR vt cv c2 cexp co cR c2 cexp co caddc co cdiv
      co citg wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co cR cneg c2
      cR cmul co caddc co ci vt cv cmul co caddc co vx cc cc0 csn cdif c1 vx
      cv cdiv co cmpt cfv cc wph vt cv cR cneg cR cneg c2 cR cmul co caddc co
      cicc co wcel wa vx cR cneg c2 cR cmul co caddc co ci vt cv cmul co caddc
      co wph cR cneg c2 cR cmul co caddc co ci vt cv cmul co caddc co cc cc0
      csn cdif wcel vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph vt
      cR rmmbkedge.1 rmmbke3 r19.21bi rmmbkercl wph vx vt cR rmmbkedge.1
      rmmbke3b itgre wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co cR
      cneg c2 cR cmul co caddc co ci vt cv cmul co caddc co vx cc cc0 csn cdif
      c1 vx cv cdiv co cmpt cfv cre cfv cR vt cv c2 cexp co cR c2 cexp co
      caddc co cdiv co wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel wa cR cneg c2 cR cmul co caddc co ci vt cv cmul co caddc co vx
      cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre cfv cR ci vt cv cmul co
      caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre cfv cR vt cv
      c2 cexp co cR c2 cexp co caddc co cdiv co wph vt cv cR cneg cR cneg c2
      cR cmul co caddc co cicc co wcel wa cR cneg c2 cR cmul co caddc co ci vt
      cv cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cR ci
      vt cv cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre
      wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR cneg
      c2 cR cmul co caddc co ci vt cv cmul co caddc co cR ci vt cv cmul co
      caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt wph cR cneg c2 cR cmul
      co caddc co ci vt cv cmul co caddc co cR ci vt cv cmul co caddc co wceq
      vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wph cR cneg c2
      cR cmul co caddc co cR ci vt cv cmul co caddc wph cR rmmbkedge.1
      rmmbkend oveq1d adantr fveq2d fveq2d wph vt cv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel wa vx cR vt cv wph cR crp wcel vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmmbkedge.1 adantr wph
      cR cneg cR cneg c2 cR cmul co caddc co cicc co cr vt cv wph cR
      rmmbkedge.1 rmmbkiss sselda rmmbkp3v eqtrd itgeq2dv eqtrd $.
  $( This entire edge avoids the pole, including its endpoints. $)
  rmmbke4 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( -u R + (
    _i x. t ) ) e. ( CC \ { 0 } ) ) $=
    wph cR cneg ci vt cv cmul co caddc co cc cc0 csn cdif wcel vt cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wph vt cv cR cneg cR cneg c2 cR cmul
      co caddc co cicc co wcel wa cR cneg ci vt cv cmul co caddc co cR cneg ci
      vt cv cmul co caddc co cc cc0 csn cdif wph vt cv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel wa cR cneg ci vt cv cmul co caddc co eqidd
      wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR vt
      cv wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co
      wcel rmmbkedge.1 adantr wph cR cneg cR cneg c2 cR cmul co caddc co cicc
      co cr vt cv wph cR rmmbkedge.1 rmmbkiss sselda rmmbkp4 eqeltrd ralrimiva
      $.
  $( Continuity along this edge implies integrability. $)
  rmmbke4b $p |- ( ph -> ( t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) |-> ( ( x
    e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( -u R + ( _i x. t ) ) ) ) e. L^1 ) $=
    wph vt cc cc0 csn cdif c2 cR cmul co vx cc cc0 csn cdif c1 vx cv cdiv co
      cmpt cR cneg cR cneg wph cR wph cR rmmbkedge.1 rpred renegcld wph cR wph
      cR rmmbkedge.1 rpred renegcld wph cR rmmbkedge.1 rmmbklen vx cc cc0 csn
      cdif c1 vx cv cdiv co cmpt cc cc0 csn cdif cc ccncf co wcel wph vx
      rmmbkcn a1i wph vt cR rmmbkedge.1 rmmbke4 rmexpathv $.
  $( The integral along this edge is a complex number. $)
  rmmbke4c $p |- ( ph -> S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( x e. ( CC \
    { 0 } ) |-> ( 1 / x ) ) ` ( -u R + ( _i x. t ) ) ) _d t e. CC ) $=
    wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co cR cneg ci vt cv
      cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cc wph vt
      cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa vx cR cneg ci
      vt cv cmul co caddc co wph cR cneg ci vt cv cmul co caddc co cc cc0 csn
      cdif wcel vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cR
      rmmbkedge.1 rmmbke4 r19.21bi rmmbkercl wph vx vt cR rmmbkedge.1 rmmbke4b
      itgcl $.
  $( The relevant component of this edge integral is the integral of the
    signed common profile. $)
  rmmbke4p $p |- ( ph -> ( Re ` S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( ( x e.
    ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( -u R + ( _i x. t ) ) ) _d t ) = S. ( -u
    R [,] ( -u R + ( 2 x. R ) ) ) -u ( R / ( ( t ^ 2 ) + ( R ^ 2 ) ) ) _d t )
    $=
    wph vt cR cneg cR cneg c2 cR cmul co caddc co cicc co cR cneg ci vt cv
      cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv citg cre
      cfv vt cR cneg cR cneg c2 cR cmul co caddc co cicc co cR cneg ci vt cv
      cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre cfv
      citg vt cR cneg cR cneg c2 cR cmul co caddc co cicc co cR vt cv c2 cexp
      co cR c2 cexp co caddc co cdiv co cneg citg wph vt cR cneg cR cneg c2 cR
      cmul co caddc co cicc co cR cneg ci vt cv cmul co caddc co vx cc cc0 csn
      cdif c1 vx cv cdiv co cmpt cfv cc wph vt cv cR cneg cR cneg c2 cR cmul
      co caddc co cicc co wcel wa vx cR cneg ci vt cv cmul co caddc co wph cR
      cneg ci vt cv cmul co caddc co cc cc0 csn cdif wcel vt cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wph vt cR rmmbkedge.1 rmmbke4 r19.21bi
      rmmbkercl wph vx vt cR rmmbkedge.1 rmmbke4b itgre wph vt cR cneg cR cneg
      c2 cR cmul co caddc co cicc co cR cneg ci vt cv cmul co caddc co vx cc
      cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre cfv cR vt cv c2 cexp co cR c2
      cexp co caddc co cdiv co cneg wph vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel wa cR cneg ci vt cv cmul co caddc co vx cc cc0 csn
      cdif c1 vx cv cdiv co cmpt cfv cre cfv cR cneg ci vt cv cmul co caddc co
      vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre cfv cR vt cv c2 cexp co
      cR c2 cexp co caddc co cdiv co cneg wph vt cv cR cneg cR cneg c2 cR cmul
      co caddc co cicc co wcel wa cR cneg ci vt cv cmul co caddc co vx cc cc0
      csn cdif c1 vx cv cdiv co cmpt cfv cR cneg ci vt cv cmul co caddc co vx
      cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre wph vt cv cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wcel wa cR cneg ci vt cv cmul co caddc co
      cR cneg ci vt cv cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co
      cmpt wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR
      cneg ci vt cv cmul co caddc co eqidd fveq2d fveq2d wph vt cv cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel wa vx cR vt cv wph cR crp wcel
      vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel rmmbkedge.1
      adantr wph cR cneg cR cneg c2 cR cmul co caddc co cicc co cr vt cv wph
      cR rmmbkedge.1 rmmbkiss sselda rmmbkp4v eqtrd itgeq2dv eqtrd $.
$}
