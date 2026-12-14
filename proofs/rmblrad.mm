${
  $d y ph $.
  $d y R $.
  $d y C $.
  rmblra.1 $e |- ( ph -> R e. RR ) $.
  rmblra.2 $e |- ( ph -> 0 < R ) $.
  rmblra.3 $e |- ( ph -> R < 1 ) $.
  rmblra.4 $e |- ( ph -> C e. CC ) $.
  rmblra.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( The rotated involution forming the radicand is holomorphic on the entire
    disk. $)
  rmblrahol $p |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D ( y
    e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( R - ( C x. y ) ) / ( 1 - ( R x.
    ( C x. y ) ) ) ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cc
      vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC
      vy cv cmul co cmul co cmin co cdiv co cmpt cdv co cdm cc0 c1 cabs cmin
      ccom cbl cfv co ssid wph cc vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy
      cv cmul co cmin co c1 cR cC vy cv cmul co cmul co cmin co cdiv co cmpt
      cdv co cdm vy cc0 c1 cabs cmin ccom cbl cfv co cc0 cC c1 cmul co cmin co
      c1 cR cC vy cv cmul co cmul co cmin co cmul co cc0 cR cC c1 cmul co cmul
      co cmin co cR cC vy cv cmul co cmin co cmul co cmin co c1 cR cC vy cv
      cmul co cmul co cmin co c2 cexp co cdiv co cmpt cdm cc0 c1 cabs cmin
      ccom cbl cfv co wph cc vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv
      cmul co cmin co c1 cR cC vy cv cmul co cmul co cmin co cdiv co cmpt cdv
      co vy cc0 c1 cabs cmin ccom cbl cfv co cc0 cC c1 cmul co cmin co c1 cR
      cC vy cv cmul co cmul co cmin co cmul co cc0 cR cC c1 cmul co cmul co
      cmin co cR cC vy cv cmul co cmin co cmul co cmin co c1 cR cC vy cv cmul
      co cmul co cmin co c2 cexp co cdiv co cmpt wph vy cC cR cc0 c1 cabs cmin
      ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel
      wph rmdkbop a1i rmblra.1 rmblra.4 wph vy cC cR rmblra.1 wph cc0 cR wph
      0red rmblra.1 rmblra.2 ltled rmblra.3 rmblra.4 rmblra.5 rmblfnnz rmblqdv
      dmeqd wph vy vy cc0 c1 cabs cmin ccom cbl cfv co cc0 cC c1 cmul co cmin
      co c1 cR cC vy cv cmul co cmul co cmin co cmul co cc0 cR cC c1 cmul co
      cmul co cmin co cR cC vy cv cmul co cmin co cmul co cmin co c1 cR cC vy
      cv cmul co cmul co cmin co c2 cexp co cdiv co cmpt cc0 c1 cabs cmin ccom
      cbl cfv co cc0 cC c1 cmul co cmin co c1 cR cC vy cv cmul co cmul co cmin
      co cmul co cc0 cR cC c1 cmul co cmul co cmin co cR cC vy cv cmul co cmin
      co cmul co cmin co c1 cR cC vy cv cmul co cmul co cmin co c2 cexp co
      cdiv co cc vy cc0 c1 cabs cmin ccom cbl cfv co cc0 cC c1 cmul co cmin co
      c1 cR cC vy cv cmul co cmul co cmin co cmul co cc0 cR cC c1 cmul co cmul
      co cmin co cR cC vy cv cmul co cmin co cmul co cmin co c1 cR cC vy cv
      cmul co cmul co cmin co c2 cexp co cdiv co cmpt eqid wph vy cC cR cc0 c1
      cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn
      cfv wcel wph rmdkbop a1i rmblra.1 rmblra.4 wph vy cC cR rmblra.1 wph cc0
      cR wph 0red rmblra.1 rmblra.2 ltled rmblra.3 rmblra.4 rmblra.5 rmblfnnz
      rmblqdcl dmmptd eqtrd sseqtrrid $.
  $( The rotated involution is a complex-valued function on the disk. $)
  rmblraf $p |- ( ph -> ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( R - ( C
    x. y ) ) / ( 1 - ( R x. ( C x. y ) ) ) ) ) : ( 0 ( ball ` ( abs o. - ) ) 1
    ) --> CC ) $=
    wph vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR
      cC vy cv cmul co cmul co cmin co cdiv co cc wph vy cC cR cc0 c1 cabs
      cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv
      wcel wph rmdkbop a1i rmblra.1 rmblra.4 wph vy cC cR rmblra.1 wph cc0 cR
      wph 0red rmblra.1 rmblra.2 ltled rmblra.3 rmblra.4 rmblra.5 rmblfnnz
      rmblqcl fmpttd $.
  $d y Z $.
  rmblra.z $e |- ( ph -> Z e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  $( Evaluation of the rotated involution at a disk point. $)
  rmblrafv $p |- ( ph -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( R -
    ( C x. y ) ) / ( 1 - ( R x. ( C x. y ) ) ) ) ) ` Z ) = ( ( R - ( C x. Z )
    ) / ( 1 - ( R x. ( C x. Z ) ) ) ) ) $=
    wph vy cZ cR cC vy cv cmul co cmin co c1 cR cC vy cv cmul co cmul co cmin
      co cdiv co cR cC cZ cmul co cmin co c1 cR cC cZ cmul co cmul co cmin co
      cdiv co cc0 c1 cabs cmin ccom cbl cfv co vy cc0 c1 cabs cmin ccom cbl
      cfv co cR cC vy cv cmul co cmin co c1 cR cC vy cv cmul co cmul co cmin
      co cdiv co cmpt cc vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul
      co cmin co c1 cR cC vy cv cmul co cmul co cmin co cdiv co cmpt eqid wph
      vy cv cZ wceq wa cR cC vy cv cmul co cmin co cR cC cZ cmul co cmin co c1
      cR cC vy cv cmul co cmul co cmin co c1 cR cC cZ cmul co cmul co cmin co
      cdiv wph vy cv cZ wceq wa cC vy cv cmul co cC cZ cmul co cR cmin wph vy
      cv cZ wceq wa vy cv cZ cC cmul wph vy cv cZ wceq simpr oveq2d oveq2d wph
      vy cv cZ wceq wa cR cC vy cv cmul co cmul co cR cC cZ cmul co cmul co c1
      cmin wph vy cv cZ wceq wa cC vy cv cmul co cC cZ cmul co cR cmul wph vy
      cv cZ wceq wa vy cv cZ cC cmul wph vy cv cZ wceq simpr oveq2d oveq2d
      oveq2d oveq12d rmblra.z wph cC cR cZ rmblra.1 wph cc0 cR wph 0red
      rmblra.1 rmblra.2 ltled rmblra.3 rmblra.4 rmblra.5 wph cZ cc0 c1 cabs
      cmin ccom cbl cfv co wcel cZ cc wcel rmblra.z cZ cc0 c1 cabs cmin ccom
      cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr cZ rmdkbel simplbi syl
      wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cabs cfv c1 clt wbr
      rmblra.z cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv
      c1 clt wbr cZ rmdkbel simprbi syl rmblmcl fvmptd2 $.
$}

${
  rmbladdr.1 $e |- ( ph -> R e. RR ) $.
  rmbladdr.2 $e |- ( ph -> 0 < R ) $.
  rmbladdr.3 $e |- ( ph -> R < 1 ) $.
  rmbladdr.4 $e |- ( ph -> C e. CC ) $.
  rmbladdr.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( The omitted point with direction conjugate to C may be written R/C. $)
  rmbladdr $p |- ( ph -> ( ( * ` C ) x. R ) = ( R / C ) ) $=
    wph cC cC ccj cfv cR cmul co cR rmbladdr.4 wph cC ccj cfv cR wph cC
      rmbladdr.4 cjcld wph cR rmbladdr.1 recnd mulcld wph cC rmbladdr.4
      rmbladdr.5 rmmbunit wph cC cR rmbladdr.4 rmbladdr.5 wph cR rmbladdr.1
      recnd rmmbunrot mvllmuld $.
$}

${
  $d x ph $.
  $d x A $.
  $d x F $.
  $d x R $.
  $d x C $.
  $d x y $.
  $d y ph $.
  $d y F $.
  $d y C $.
  $d y R $.
  $d y A $.
  rmblrad.1 $e |- ( ph -> R e. RR ) $.
  rmblrad.2 $e |- ( ph -> 0 < R ) $.
  rmblrad.3 $e |- ( ph -> R < 1 ) $.
  rmblrad.4 $e |- ( ph -> C e. CC ) $.
  rmblrad.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblrad.6 $e |- ( ph -> F : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  $( The pulled-back radicand is complex-valued on the original source. $)
  rmblradf $p |- ( ph -> ( x e. A |-> ( ( R - ( C x. ( F ` x ) ) ) / ( 1 - ( R
    x. ( C x. ( F ` x ) ) ) ) ) ) : A --> CC ) $=
    wph vx cA cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co
      cmul co cmin co cdiv co cc wph vx cv cA wcel wa cC cR vx cv cF cfv wph
      cR cr wcel vx cv cA wcel rmblrad.1 adantr wph cc0 cR cle wbr vx cv cA
      wcel wph cc0 cR wph 0red rmblrad.1 rmblrad.2 ltled adantr wph cR c1 clt
      wbr vx cv cA wcel rmblrad.3 adantr wph cC cc wcel vx cv cA wcel
      rmblrad.4 adantr wph cC cabs cfv c1 wceq vx cv cA wcel rmblrad.5 adantr
      wph vx cv cA wcel wa vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cF cfv cc wcel wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF
      rmblrad.6 ffvelcdmda vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cF cfv cc wcel vx cv cF cfv cabs cfv c1 clt wbr vx cv cF cfv
      rmdkbel simplbi syl wph vx cv cA wcel wa vx cv cF cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vx cv cF cfv cabs cfv c1 clt wbr wph cA cc0 c1 cabs
      cmin ccom cbl cfv co vx cv cF rmblrad.6 ffvelcdmda vx cv cF cfv cc0 c1
      cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel vx cv cF cfv cabs
      cfv c1 clt wbr vx cv cF cfv rmdkbel simprbi syl rmblmcl fmpttd $.
  $( The pulled-back radicand takes values in the disk. $)
  rmblradisk $p |- ( ph -> ( x e. A |-> ( ( R - ( C x. ( F ` x ) ) ) / ( 1 - (
    R x. ( C x. ( F ` x ) ) ) ) ) ) : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) )
    $=
    wph vx cA cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co
      cmul co cmin co cdiv co cc0 c1 cabs cmin ccom cbl cfv co wph vx cv cA
      wcel wa cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co
      cmul co cmin co cdiv co cc wcel cR cC vx cv cF cfv cmul co cmin co c1 cR
      cC vx cv cF cfv cmul co cmul co cmin co cdiv co cabs cfv c1 clt wbr cR
      cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co cmul co
      cmin co cdiv co cc0 c1 cabs cmin ccom cbl cfv co wcel wph vx cv cA wcel
      wa cC cR vx cv cF cfv wph cR cr wcel vx cv cA wcel rmblrad.1 adantr wph
      cc0 cR cle wbr vx cv cA wcel wph cc0 cR wph 0red rmblrad.1 rmblrad.2
      ltled adantr wph cR c1 clt wbr vx cv cA wcel rmblrad.3 adantr wph cC cc
      wcel vx cv cA wcel rmblrad.4 adantr wph cC cabs cfv c1 wceq vx cv cA
      wcel rmblrad.5 adantr wph vx cv cA wcel wa vx cv cF cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vx cv cF cfv cc wcel wph cA cc0 c1 cabs cmin ccom
      cbl cfv co vx cv cF rmblrad.6 ffvelcdmda vx cv cF cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vx cv cF cfv cc wcel vx cv cF cfv cabs cfv c1 clt
      wbr vx cv cF cfv rmdkbel simplbi syl wph vx cv cA wcel wa vx cv cF cfv
      cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cabs cfv c1 clt wbr
      wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF rmblrad.6 ffvelcdmda vx
      cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel vx
      cv cF cfv cabs cfv c1 clt wbr vx cv cF cfv rmdkbel simprbi syl rmblmcl
      wph vx cv cA wcel wa cC cR vx cv cF cfv wph cR cr wcel vx cv cA wcel
      rmblrad.1 adantr wph cc0 cR cle wbr vx cv cA wcel wph cc0 cR wph 0red
      rmblrad.1 rmblrad.2 ltled adantr wph cR c1 clt wbr vx cv cA wcel
      rmblrad.3 adantr wph cC cc wcel vx cv cA wcel rmblrad.4 adantr wph cC
      cabs cfv c1 wceq vx cv cA wcel rmblrad.5 adantr wph vx cv cA wcel wa vx
      cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel wph
      cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF rmblrad.6 ffvelcdmda vx cv
      cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel vx cv
      cF cfv cabs cfv c1 clt wbr vx cv cF cfv rmdkbel simplbi syl wph vx cv cA
      wcel wa vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv
      cabs cfv c1 clt wbr wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF
      rmblrad.6 ffvelcdmda vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cF cfv cc wcel vx cv cF cfv cabs cfv c1 clt wbr vx cv cF cfv
      rmdkbel simprbi syl rmblmlt cR cC vx cv cF cfv cmul co cmin co c1 cR cC
      vx cv cF cfv cmul co cmul co cmin co cdiv co rmdkbel sylanbrc fmpttd $.
  $( Evaluation of the pulled-back radicand. $)
  rmblradval $p |- ( ( ph /\ x e. A ) -> ( ( x e. A |-> ( ( R - ( C x. ( F ` x
    ) ) ) / ( 1 - ( R x. ( C x. ( F ` x ) ) ) ) ) ) ` x ) = ( ( R - ( C x. ( F
    ` x ) ) ) / ( 1 - ( R x. ( C x. ( F ` x ) ) ) ) ) ) $=
    wph vx cA cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co
      cmul co cmin co cdiv co vx cA cR cC vx cv cF cfv cmul co cmin co c1 cR
      cC vx cv cF cfv cmul co cmul co cmin co cdiv co cmpt cc wph vx cA cR cC
      vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co cmul co cmin
      co cdiv co cmpt eqidd wph vx cv cA wcel wa cC cR vx cv cF cfv wph cR cr
      wcel vx cv cA wcel rmblrad.1 adantr wph cc0 cR cle wbr vx cv cA wcel wph
      cc0 cR wph 0red rmblrad.1 rmblrad.2 ltled adantr wph cR c1 clt wbr vx cv
      cA wcel rmblrad.3 adantr wph cC cc wcel vx cv cA wcel rmblrad.4 adantr
      wph cC cabs cfv c1 wceq vx cv cA wcel rmblrad.5 adantr wph vx cv cA wcel
      wa vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc
      wcel wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF rmblrad.6
      ffvelcdmda vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF
      cfv cc wcel vx cv cF cfv cabs cfv c1 clt wbr vx cv cF cfv rmdkbel
      simplbi syl wph vx cv cA wcel wa vx cv cF cfv cc0 c1 cabs cmin ccom cbl
      cfv co wcel vx cv cF cfv cabs cfv c1 clt wbr wph cA cc0 c1 cabs cmin
      ccom cbl cfv co vx cv cF rmblrad.6 ffvelcdmda vx cv cF cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel vx cv cF cfv cabs cfv c1
      clt wbr vx cv cF cfv rmdkbel simprbi syl rmblmcl fvmpt2d $.
  $( The radicand is the rotated involution composed with F. $)
  rmblradco $p |- ( ph -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( R -
    ( C x. y ) ) / ( 1 - ( R x. ( C x. y ) ) ) ) ) o. F ) = ( x e. A |-> ( ( R
    - ( C x. ( F ` x ) ) ) / ( 1 - ( R x. ( C x. ( F ` x ) ) ) ) ) ) ) $=
    wph vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR
      cC vy cv cmul co cmul co cmin co cdiv co cmpt cF ccom vx cA vx cv cF cfv
      vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC
      vy cv cmul co cmul co cmin co cdiv co cmpt cfv cmpt vx cA cR cC vx cv cF
      cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co cmul co cmin co cdiv
      co cmpt wph cc0 c1 cabs cmin ccom cbl cfv co cc vy cc0 c1 cabs cmin ccom
      cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC vy cv cmul co cmul co
      cmin co cdiv co cmpt wf cA cc0 c1 cabs cmin ccom cbl cfv co cF wf vy cc0
      c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC vy cv
      cmul co cmul co cmin co cdiv co cmpt cF ccom vx cA vx cv cF cfv vy cc0
      c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC vy cv
      cmul co cmul co cmin co cdiv co cmpt cfv cmpt wceq wph vy cC cR
      rmblrad.1 rmblrad.2 rmblrad.3 rmblrad.4 rmblrad.5 rmblraf rmblrad.6 vx
      vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC
      vy cv cmul co cmul co cmin co cdiv co cmpt cF cA cc0 c1 cabs cmin ccom
      cbl cfv co cc fcompt syl2anc wph vx cA vx cv cF cfv vy cc0 c1 cabs cmin
      ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC vy cv cmul co cmul
      co cmin co cdiv co cmpt cfv cR cC vx cv cF cfv cmul co cmin co c1 cR cC
      vx cv cF cfv cmul co cmul co cmin co cdiv co wph vx cv cA wcel wa vy cC
      cR vx cv cF cfv wph cR cr wcel vx cv cA wcel rmblrad.1 adantr wph cc0 cR
      clt wbr vx cv cA wcel rmblrad.2 adantr wph cR c1 clt wbr vx cv cA wcel
      rmblrad.3 adantr wph cC cc wcel vx cv cA wcel rmblrad.4 adantr wph cC
      cabs cfv c1 wceq vx cv cA wcel rmblrad.5 adantr wph cA cc0 c1 cabs cmin
      ccom cbl cfv co vx cv cF rmblrad.6 ffvelcdmda rmblrafv mpteq2dva eqtrd
      $.
${
  rmblradbase.1 $e |- ( ph -> 0 e. A ) $.
  rmblradbase.2 $e |- ( ph -> ( F ` 0 ) = 0 ) $.
  $( If F fixes zero then the radicand has positive value R there. $)
  rmblrad0 $p |- ( ph -> ( ( x e. A |-> ( ( R - ( C x. ( F ` x ) ) ) / ( 1 - (
    R x. ( C x. ( F ` x ) ) ) ) ) ) ` 0 ) = R ) $=
    wph cc0 vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1
      cR cC vy cv cmul co cmul co cmin co cdiv co cmpt cF ccom cfv cc0 vx cA
      cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co cmul co
      cmin co cdiv co cmpt cfv cR wph cc0 vy cc0 c1 cabs cmin ccom cbl cfv co
      cR cC vy cv cmul co cmin co c1 cR cC vy cv cmul co cmul co cmin co cdiv
      co cmpt cF ccom vx cA cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv
      cF cfv cmul co cmul co cmin co cdiv co cmpt wph vx vy cA cC cR cF
      rmblrad.1 rmblrad.2 rmblrad.3 rmblrad.4 rmblrad.5 rmblrad.6 rmblradco
      fveq1d wph cc0 vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co
      cmin co c1 cR cC vy cv cmul co cmul co cmin co cdiv co cmpt cF ccom cfv
      cR cC cc0 cmul co cmin co c1 cR cC cc0 cmul co cmul co cmin co cdiv co
      cR cc0 cmin co c1 cR cc0 cmul co cmin co cdiv co cR wph cc0 vy cc0 c1
      cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC vy cv
      cmul co cmul co cmin co cdiv co cmpt cF ccom cfv cc0 cF cfv vy cc0 c1
      cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC vy cv
      cmul co cmul co cmin co cdiv co cmpt cfv cc0 vy cc0 c1 cabs cmin ccom
      cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC vy cv cmul co cmul co
      cmin co cdiv co cmpt cfv cR cC cc0 cmul co cmin co c1 cR cC cc0 cmul co
      cmul co cmin co cdiv co wph cA cc0 c1 cabs cmin ccom cbl cfv co cc0 vy
      cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC vy
      cv cmul co cmul co cmin co cdiv co cmpt cF rmblrad.6 rmblradbase.1
      fvco3d wph cc0 cF cfv cc0 vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy
      cv cmul co cmin co c1 cR cC vy cv cmul co cmul co cmin co cdiv co cmpt
      rmblradbase.2 fveq2d wph vy cC cR cc0 rmblrad.1 rmblrad.2 rmblrad.3
      rmblrad.4 rmblrad.5 cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel wph rmdkb0
      a1i rmblrafv 3eqtrd wph cR cC cc0 cmul co cmin co cR cc0 cmin co c1 cR
      cC cc0 cmul co cmul co cmin co c1 cR cc0 cmul co cmin co cdiv wph cC cc0
      cmul co cc0 cR cmin wph cC rmblrad.4 mul01d oveq2d wph cR cC cc0 cmul co
      cmul co cR cc0 cmul co c1 cmin wph cC cc0 cmul co cc0 cR cmul wph cC
      rmblrad.4 mul01d oveq2d oveq2d oveq12d wph cR rmblrad.1 rmmb0 3eqtrd
      eqtr3d $.
$}

  rmblrad.hol $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  $( Holomorphicity on the original source follows by composition and does not
    require openness of the image of F. $)
  rmblradh $p |- ( ph -> A C_ dom ( CC _D ( x e. A |-> ( ( R - ( C x. ( F ` x
    ) ) ) / ( 1 - ( R x. ( C x. ( F ` x ) ) ) ) ) ) ) ) $=
    wph cA cc vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co
      c1 cR cC vy cv cmul co cmul co cmin co cdiv co cmpt cF ccom cdv co cdm
      cc vx cA cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul
      co cmul co cmin co cdiv co cmpt cdv co cdm wph cA cc0 c1 cabs cmin ccom
      cbl cfv co cc cF vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co
      cmin co c1 cR cC vy cv cmul co cmul co cmin co cdiv co cmpt rmblrad.6
      wph vy cC cR rmblrad.1 rmblrad.2 rmblrad.3 rmblrad.4 rmblrad.5 rmblraf
      rmblrad.hol wph vy cC cR rmblrad.1 rmblrad.2 rmblrad.3 rmblrad.4
      rmblrad.5 rmblrahol rmancomp wph cc vy cc0 c1 cabs cmin ccom cbl cfv co
      cR cC vy cv cmul co cmin co c1 cR cC vy cv cmul co cmul co cmin co cdiv
      co cmpt cF ccom cdv co cc vx cA cR cC vx cv cF cfv cmul co cmin co c1 cR
      cC vx cv cF cfv cmul co cmul co cmin co cdiv co cmpt cdv co wph vy cc0
      c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC vy cv
      cmul co cmul co cmin co cdiv co cmpt cF ccom vx cA cR cC vx cv cF cfv
      cmul co cmin co c1 cR cC vx cv cF cfv cmul co cmul co cmin co cdiv co
      cmpt cc cdv wph vx vy cA cC cR cF rmblrad.1 rmblrad.2 rmblrad.3
      rmblrad.4 rmblrad.5 rmblrad.6 rmblradco oveq2d dmeqd sseqtrd $.
  rmblrad.miss $e |- ( ph -> -. ( R / C ) e. ran F ) $.
  $( Omission of the point R/C rules out a zero at each source point. $)
  rmblradnz $p |- ( ( ph /\ x e. A ) -> ( ( x e. A |-> ( ( R - ( C x. ( F ` x
    ) ) ) / ( 1 - ( R x. ( C x. ( F ` x ) ) ) ) ) ) ` x ) =/= 0 ) $=
    wph vx cv cA wcel wa vx cv vx cA cR cC vx cv cF cfv cmul co cmin co c1 cR
      cC vx cv cF cfv cmul co cmul co cmin co cdiv co cmpt cfv cR cC vx cv cF
      cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co cmul co cmin co cdiv
      co cc0 wph vx cA cC cR cF rmblrad.1 rmblrad.2 rmblrad.3 rmblrad.4
      rmblrad.5 rmblrad.6 rmblradval wph vx cv cA wcel wa cC cR vx cv cF cfv
      wph cR cr wcel vx cv cA wcel rmblrad.1 adantr wph cc0 cR clt wbr vx cv
      cA wcel rmblrad.2 adantr wph cR c1 clt wbr vx cv cA wcel rmblrad.3
      adantr wph cC cc wcel vx cv cA wcel rmblrad.4 adantr wph cC cabs cfv c1
      wceq vx cv cA wcel rmblrad.5 adantr wph vx cv cA wcel wa vx cv cF cfv
      cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel wph cA cc0 c1
      cabs cmin ccom cbl cfv co vx cv cF rmblrad.6 ffvelcdmda vx cv cF cfv cc0
      c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel vx cv cF cfv cabs
      cfv c1 clt wbr vx cv cF cfv rmdkbel simplbi syl wph vx cv cA wcel wa vx
      cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cabs cfv c1
      clt wbr wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF rmblrad.6
      ffvelcdmda vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF
      cfv cc wcel vx cv cF cfv cabs cfv c1 clt wbr vx cv cF cfv rmdkbel
      simprbi syl wph vx cv cA wcel wa cC ccj cfv cR cmul co cR cC cdiv co vx
      cv cF cfv wph vx cv cA wcel wa cC cR wph cR cr wcel vx cv cA wcel
      rmblrad.1 adantr wph cc0 cR clt wbr vx cv cA wcel rmblrad.2 adantr wph
      cR c1 clt wbr vx cv cA wcel rmblrad.3 adantr wph cC cc wcel vx cv cA
      wcel rmblrad.4 adantr wph cC cabs cfv c1 wceq vx cv cA wcel rmblrad.5
      adantr rmbladdr wph vx cv cA wcel wa vx cv cF cfv cR cC cdiv co wph vx
      cv cA wcel wa vx cv cF cfv cF crn wcel vx cv cF cfv cR cC cdiv co wne
      wph vx cv cA wcel wa cA vx cv cF wph cF cA wfn vx cv cA wcel wph cA cc0
      c1 cabs cmin ccom cbl cfv co cF rmblrad.6 ffnd adantr wph vx cv cA wcel
      simpr fnfvelrnd wph vx cv cF cfv cF crn wcel vx cv cF cfv cR cC cdiv co
      wne wi vx cv cA wcel wph cR cC cdiv co cF crn wcel wn vx cv cF cfv cF
      crn wcel vx cv cF cfv cR cC cdiv co wne wi rmblrad.miss cR cC cdiv co cF
      crn vx cv cF cfv nelelne syl adantr mpd necomd eqnetrd rmmbmiss eqnetrd
      $.
  $( The range of the radicand misses zero. $)
  rmblradnr $p |- ( ph -> -. 0 e. ran ( x e. A |-> ( ( R - ( C x. ( F ` x ) )
    ) / ( 1 - ( R x. ( C x. ( F ` x ) ) ) ) ) ) ) $=
    wph vx cA cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co
      cmul co cmin co cdiv co cc0 vx cA cR cC vx cv cF cfv cmul co cmin co c1
      cR cC vx cv cF cfv cmul co cmul co cmin co cdiv co cmpt cc wph vx nfv vx
      cA cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co cmul
      co cmin co cdiv co cmpt eqid wph 0cnd wph vx cv cA wcel wa cR cC vx cv
      cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co cmul co cmin co
      cdiv co cc0 wph vx cv cA wcel wa cC cR vx cv cF cfv wph cR cr wcel vx cv
      cA wcel rmblrad.1 adantr wph cc0 cR clt wbr vx cv cA wcel rmblrad.2
      adantr wph cR c1 clt wbr vx cv cA wcel rmblrad.3 adantr wph cC cc wcel
      vx cv cA wcel rmblrad.4 adantr wph cC cabs cfv c1 wceq vx cv cA wcel
      rmblrad.5 adantr wph vx cv cA wcel wa vx cv cF cfv cc0 c1 cabs cmin ccom
      cbl cfv co wcel vx cv cF cfv cc wcel wph cA cc0 c1 cabs cmin ccom cbl
      cfv co vx cv cF rmblrad.6 ffvelcdmda vx cv cF cfv cc0 c1 cabs cmin ccom
      cbl cfv co wcel vx cv cF cfv cc wcel vx cv cF cfv cabs cfv c1 clt wbr vx
      cv cF cfv rmdkbel simplbi syl wph vx cv cA wcel wa vx cv cF cfv cc0 c1
      cabs cmin ccom cbl cfv co wcel vx cv cF cfv cabs cfv c1 clt wbr wph cA
      cc0 c1 cabs cmin ccom cbl cfv co vx cv cF rmblrad.6 ffvelcdmda vx cv cF
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel vx cv cF
      cfv cabs cfv c1 clt wbr vx cv cF cfv rmdkbel simprbi syl wph vx cv cA
      wcel wa cC ccj cfv cR cmul co cR cC cdiv co vx cv cF cfv wph vx cv cA
      wcel wa cC cR wph cR cr wcel vx cv cA wcel rmblrad.1 adantr wph cc0 cR
      clt wbr vx cv cA wcel rmblrad.2 adantr wph cR c1 clt wbr vx cv cA wcel
      rmblrad.3 adantr wph cC cc wcel vx cv cA wcel rmblrad.4 adantr wph cC
      cabs cfv c1 wceq vx cv cA wcel rmblrad.5 adantr rmbladdr wph vx cv cA
      wcel wa vx cv cF cfv cR cC cdiv co wph vx cv cA wcel wa vx cv cF cfv cF
      crn wcel vx cv cF cfv cR cC cdiv co wne wph vx cv cA wcel wa cA vx cv cF
      wph cF cA wfn vx cv cA wcel wph cA cc0 c1 cabs cmin ccom cbl cfv co cF
      rmblrad.6 ffnd adantr wph vx cv cA wcel simpr fnfvelrnd wph vx cv cF cfv
      cF crn wcel vx cv cF cfv cR cC cdiv co wne wi vx cv cA wcel wph cR cC
      cdiv co cF crn wcel wn vx cv cF cfv cF crn wcel vx cv cF cfv cR cC cdiv
      co wne wi rmblrad.miss cR cC cdiv co cF crn vx cv cF cfv nelelne syl
      adantr mpd necomd eqnetrd rmmbmiss necomd nelrnmpt $.
$}
