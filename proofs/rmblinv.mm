${
  rmblrec.1 $e |- ( ph -> F : A --> D ) $.
  rmblrec.2 $e |- ( ph -> G : D --> E ) $.
  rmblrec.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmblrec.4 $e |- ( ph -> D C_ dom ( CC _D G ) ) $.
  rmblrec.5 $e |- ( ph -> ( G o. F ) = ( _I |` A ) ) $.
  rmblrec.6 $e |- ( ph -> Z e. A ) $.
  $( The derivatives of a holomorphic map and its holomorphic left inverse
    multiply to one at corresponding points. $)
  rmblrec $p |- ( ph -> ( ( ( CC _D G ) ` ( F ` Z ) ) x. ( ( CC _D F ) ` Z ) )
    = 1 ) $=
    wph cZ cc cG cF ccom cdv co cfv cZ cc cid cA cres cdv co cfv cZ cF cfv cc
      cG cdv co cfv cZ cc cF cdv co cfv cmul co c1 wph cZ cc cG cF ccom cdv co
      cc cid cA cres cdv co wph cG cF ccom cid cA cres cc cdv rmblrec.5 oveq2d
      fveq1d wph cZ cc cc cG cF cD cA wph cD cE cG rmblrec.2 rmblrec.4 rmanf
      wph cD cG rmblrec.4 rmanss rmblrec.1 wph cA cF rmblrec.3 rmanss cc cr cc
      cpr wcel wph cnelprrecn a1i cc cr cc cpr wcel wph cnelprrecn a1i wph cD
      cc cG cdv co cdm cZ cF cfv rmblrec.4 wph cA cD cZ cF rmblrec.1 rmblrec.6
      ffvelcdmd sseldd wph cA cc cF cdv co cdm cZ rmblrec.3 rmblrec.6 sseldd
      dvco wph cA ccnfld ctopn cfv wcel cZ cA wcel cZ cc cid cA cres cdv co
      cfv c1 wceq wph cA cD cF rmblrec.1 rmblrec.3 rmanop rmblrec.6 cA cZ
      rmanidv syl2anc 3eqtr3d $.
  $( A holomorphic left inverse rules out critical points. $)
  rmblrecnz $p |- ( ph -> ( ( CC _D F ) ` Z ) =/= 0 ) $=
    wph cZ cF cfv cc cG cdv co cfv cZ cc cF cdv co cfv wph cc cG cdv co cdm cc
      cZ cF cfv cc cG cdv co cc cG cdv co cdm cc cc cG cdv co wf wph cG dvfcn
      a1i wph cD cc cG cdv co cdm cZ cF cfv rmblrec.4 wph cA cD cZ cF
      rmblrec.1 rmblrec.6 ffvelcdmd sseldd ffvelcdmd wph cc cF cdv co cdm cc
      cZ cc cF cdv co cc cF cdv co cdm cc cc cF cdv co wf wph cF dvfcn a1i wph
      cA cc cF cdv co cdm cZ rmblrec.3 rmblrec.6 sseldd ffvelcdmd wph cZ cF
      cfv cc cG cdv co cfv cZ cc cF cdv co cfv cmul co c1 cc0 wph cA cD cE cF
      cG cZ rmblrec.1 rmblrec.2 rmblrec.3 rmblrec.4 rmblrec.5 rmblrec.6
      rmblrec c1 cc0 wne wph ax-1ne0 a1i eqnetrd mulne0bbd $.
  rmblat.1 $e |- ( ph -> ( F ` Z ) = Z ) $.
  rmblat.2 $e |- ( ph -> ( ( CC _D G ) ` Z ) = T ) $.
  rmblat.3 $e |- ( ph -> T e. RR+ ) $.
  $( At a fixed point the derivative is the reciprocal of the positive
    derivative of a left inverse. $)
  rmblrecdv $p |- ( ph -> ( ( CC _D F ) ` Z ) = ( 1 / T ) ) $=
    wph cT cZ cc cF cdv co cfv c1 wph cT rmblat.3 rpcnd wph cc cF cdv co cdm
      cc cZ cc cF cdv co cc cF cdv co cdm cc cc cF cdv co wf wph cF dvfcn a1i
      wph cA cc cF cdv co cdm cZ rmblrec.3 rmblrec.6 sseldd ffvelcdmd wph cT
      rmblat.3 rpne0d wph cZ cF cfv cc cG cdv co cfv cZ cc cF cdv co cfv cmul
      co cT cZ cc cF cdv co cfv cmul co c1 wph cZ cF cfv cc cG cdv co cfv cT
      cZ cc cF cdv co cfv cmul wph cZ cF cfv cc cG cdv co cfv cZ cc cG cdv co
      cfv cT wph cZ cF cfv cZ cc cG cdv co rmblat.1 fveq2d rmblat.2 eqtrd
      oveq1d wph cA cD cE cF cG cZ rmblrec.1 rmblrec.2 rmblrec.3 rmblrec.4
      rmblrec.5 rmblrec.6 rmblrec eqtr3d mvllmuld $.
$}

${
  $d x ph $.
  $d x A $.
  $d x F $.
  rmblnz.1 $e |- ( ph -> F : A --> D ) $.
  rmblnz.2 $e |- ( ph -> G : D --> E ) $.
  rmblnz.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmblnz.4 $e |- ( ph -> D C_ dom ( CC _D G ) ) $.
  rmblnz.5 $e |- ( ph -> ( G o. F ) = ( _I |` A ) ) $.
  $( Zero is absent from the range of the complex derivative whenever there is
    a holomorphic left inverse. $)
  rmblnz $p |- ( ph -> -. 0 e. ran ( CC _D F ) ) $=
    wph cc0 cc cF cdv co crn wcel vx cv cc cF cdv co cfv cc0 wceq vx cA wrex
      wph vx cv cc cF cdv co cfv cc0 wceq wn vx cA wral vx cv cc cF cdv co cfv
      cc0 wceq vx cA wrex wn wph vx cv cc cF cdv co cfv cc0 wceq wn vx cA wph
      vx cv cA wcel wa vx cv cc cF cdv co cfv cc0 wph vx cv cA wcel wa cA cD
      cE cF cG vx cv wph cA cD cF wf vx cv cA wcel rmblnz.1 adantr wph cD cE
      cG wf vx cv cA wcel rmblnz.2 adantr wph cA cc cF cdv co cdm wss vx cv cA
      wcel rmblnz.3 adantr wph cD cc cG cdv co cdm wss vx cv cA wcel rmblnz.4
      adantr wph cG cF ccom cid cA cres wceq vx cv cA wcel rmblnz.5 adantr wph
      vx cv cA wcel simpr rmblrecnz neneqd ralrimiva vx cv cc cF cdv co cfv
      cc0 wceq vx cA ralnex sylib wph cc cF cdv co cA wfn cc0 cc cF cdv co crn
      wcel vx cv cc cF cdv co cfv cc0 wceq vx cA wrex wb wph cc cF cdv co cc
      cF cdv co cdm wfn cc cF cdv co cA wfn wph cc cF cdv co cdm cc cc cF cdv
      co cc cF cdv co cdm cc cc cF cdv co wf wph cF dvfcn a1i ffnd wph cc cF
      cdv co cdm cA cc cF cdv co wph cA cD cF rmblnz.1 rmblnz.3 rmandmeq
      fneq2d mpbid vx cA cc0 cc cF cdv co fvelrnb syl mtbird $.
$}

${
  $d y ph $.
  $d y T $.
  $d y C $.
  rmblmg.1 $e |- ( ph -> T e. RR ) $.
  rmblmg.2 $e |- ( ph -> 0 <_ T ) $.
  rmblmg.3 $e |- ( ph -> T < 1 ) $.
  rmblmg.4 $e |- ( ph -> C e. CC ) $.
  $( A real disk involution multiplied by any complex constant is holomorphic
    on the disk. $)
  rmblmhol $p |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D ( y e.
    ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( C x. ( ( T - y ) / ( 1 - ( T x. y )
    ) ) ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cc
      vy cc0 c1 cabs cmin ccom cbl cfv co cC cT vy cv cmin co c1 cT vy cv cmul
      co cmin co cdiv co cmul co cmpt cdv co cdm cc0 c1 cabs cmin ccom cbl cfv
      co ssid wph cc vy cc0 c1 cabs cmin ccom cbl cfv co cC cT vy cv cmin co
      c1 cT vy cv cmul co cmin co cdiv co cmul co cmpt cdv co cdm vy cc0 c1
      cabs cmin ccom cbl cfv co cC cc0 c1 c1 cmul co cmin co c1 cT c1 vy cv
      cmul co cmul co cmin co cmul co cc0 cT c1 c1 cmul co cmul co cmin co cT
      c1 vy cv cmul co cmin co cmul co cmin co c1 cT c1 vy cv cmul co cmul co
      cmin co c2 cexp co cdiv co cmul co cmpt cdm cc0 c1 cabs cmin ccom cbl
      cfv co wph cc vy cc0 c1 cabs cmin ccom cbl cfv co cC cT vy cv cmin co c1
      cT vy cv cmul co cmin co cdiv co cmul co cmpt cdv co vy cc0 c1 cabs cmin
      ccom cbl cfv co cC cc0 c1 c1 cmul co cmin co c1 cT c1 vy cv cmul co cmul
      co cmin co cmul co cc0 cT c1 c1 cmul co cmul co cmin co cT c1 vy cv cmul
      co cmin co cmul co cmin co c1 cT c1 vy cv cmul co cmul co cmin co c2
      cexp co cdiv co cmul co cmpt wph vy cT vy cv cmin co c1 cT vy cv cmul co
      cmin co cdiv co cc0 c1 c1 cmul co cmin co c1 cT c1 vy cv cmul co cmul co
      cmin co cmul co cc0 cT c1 c1 cmul co cmul co cmin co cT c1 vy cv cmul co
      cmin co cmul co cmin co c1 cT c1 vy cv cmul co cmul co cmin co c2 cexp
      co cdiv co cC cc cc cc0 c1 cabs cmin ccom cbl cfv co cc cr cc cpr wcel
      wph cnelprrecn a1i wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cT
      vy cv wph cT cr wcel vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      rmblmg.1 adantr wph cc0 cT cle wbr vy cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel rmblmg.2 adantr wph cT c1 clt wbr vy cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel rmblmg.3 adantr wph vy cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wa vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cc wcel wph
      vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vy cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vy cv cc wcel vy cv cabs cfv c1 clt wbr vy cv
      rmdkbel simplbi syl wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa
      vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cabs cfv c1 clt wbr
      wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vy cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel vy cv cc wcel vy cv cabs cfv c1 clt wbr vy cv
      rmdkbel simprbi syl rmmbcl wph vy c1 cT cc0 c1 cabs cmin ccom cbl cfv co
      cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i
      rmblmg.1 wph 1cnd wph vy c1 cT rmblmg.1 rmblmg.2 rmblmg.3 wph 1cnd c1
      cabs cfv c1 wceq wph abs1 a1i rmblfnnz rmblqdcl wph cc vy cc0 c1 cabs
      cmin ccom cbl cfv co cT c1 vy cv cmul co cmin co c1 cT c1 vy cv cmul co
      cmul co cmin co cdiv co cmpt cdv co cc vy cc0 c1 cabs cmin ccom cbl cfv
      co cT vy cv cmin co c1 cT vy cv cmul co cmin co cdiv co cmpt cdv co vy
      cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 c1 cmul co cmin co c1 cT c1 vy
      cv cmul co cmul co cmin co cmul co cc0 cT c1 c1 cmul co cmul co cmin co
      cT c1 vy cv cmul co cmin co cmul co cmin co c1 cT c1 vy cv cmul co cmul
      co cmin co c2 cexp co cdiv co cmpt wph vy cc0 c1 cabs cmin ccom cbl cfv
      co cT c1 vy cv cmul co cmin co c1 cT c1 vy cv cmul co cmul co cmin co
      cdiv co cmpt vy cc0 c1 cabs cmin ccom cbl cfv co cT vy cv cmin co c1 cT
      vy cv cmul co cmin co cdiv co cmpt cc cdv wph vy cc0 c1 cabs cmin ccom
      cbl cfv co cT c1 vy cv cmul co cmin co c1 cT c1 vy cv cmul co cmul co
      cmin co cdiv co cT vy cv cmin co c1 cT vy cv cmul co cmin co cdiv co wph
      vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cT c1 vy cv cmul co cmin
      co cT vy cv cmin co c1 cT c1 vy cv cmul co cmul co cmin co c1 cT vy cv
      cmul co cmin co cdiv wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa
      c1 vy cv cmul co vy cv cT cmin wph vy cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wa vy cv wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vy
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cc wcel wph vy cv cc0 c1
      cabs cmin ccom cbl cfv co wcel simpr vy cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel vy cv cc wcel vy cv cabs cfv c1 clt wbr vy cv rmdkbel simplbi
      syl mullidd oveq2d wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cT
      c1 vy cv cmul co cmul co cT vy cv cmul co c1 cmin wph vy cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa c1 vy cv cmul co vy cv cT cmul wph vy cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wa vy cv wph vy cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vy cv cc wcel wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vy
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cc wcel vy cv cabs cfv c1
      clt wbr vy cv rmdkbel simplbi syl mullidd oveq2d oveq2d oveq12d
      mpteq2dva oveq2d wph vy c1 cT cc0 c1 cabs cmin ccom cbl cfv co cc0 c1
      cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmblmg.1
      wph 1cnd wph vy c1 cT rmblmg.1 rmblmg.2 rmblmg.3 wph 1cnd c1 cabs cfv c1
      wceq wph abs1 a1i rmblfnnz rmblqdv eqtr3d rmblmg.4 dvmptcmul dmeqd wph
      vy vy cc0 c1 cabs cmin ccom cbl cfv co cC cc0 c1 c1 cmul co cmin co c1
      cT c1 vy cv cmul co cmul co cmin co cmul co cc0 cT c1 c1 cmul co cmul co
      cmin co cT c1 vy cv cmul co cmin co cmul co cmin co c1 cT c1 vy cv cmul
      co cmul co cmin co c2 cexp co cdiv co cmul co cmpt cc0 c1 cabs cmin ccom
      cbl cfv co cC cc0 c1 c1 cmul co cmin co c1 cT c1 vy cv cmul co cmul co
      cmin co cmul co cc0 cT c1 c1 cmul co cmul co cmin co cT c1 vy cv cmul co
      cmin co cmul co cmin co c1 cT c1 vy cv cmul co cmul co cmin co c2 cexp
      co cdiv co cmul co cc vy cc0 c1 cabs cmin ccom cbl cfv co cC cc0 c1 c1
      cmul co cmin co c1 cT c1 vy cv cmul co cmul co cmin co cmul co cc0 cT c1
      c1 cmul co cmul co cmin co cT c1 vy cv cmul co cmin co cmul co cmin co
      c1 cT c1 vy cv cmul co cmul co cmin co c2 cexp co cdiv co cmul co cmpt
      eqid wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cC cc0 c1 c1
      cmul co cmin co c1 cT c1 vy cv cmul co cmul co cmin co cmul co cc0 cT c1
      c1 cmul co cmul co cmin co cT c1 vy cv cmul co cmin co cmul co cmin co
      c1 cT c1 vy cv cmul co cmul co cmin co c2 cexp co cdiv co wph cC cc wcel
      vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblmg.4 adantr wph vy c1 cT
      cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co ccnfld
      ctopn cfv wcel wph rmdkbop a1i rmblmg.1 wph 1cnd wph vy c1 cT rmblmg.1
      rmblmg.2 rmblmg.3 wph 1cnd c1 cabs cfv c1 wceq wph abs1 a1i rmblfnnz
      rmblqdcl mulcld dmmptd eqtrd sseqtrrid $.
$}

${
  $d y ph $.
  $d y R $.
  $d y C $.
  rmblg.1 $e |- ( ph -> R e. RR ) $.
  rmblg.2 $e |- ( ph -> 0 < R ) $.
  rmblg.3 $e |- ( ph -> R < 1 ) $.
  rmblg.4 $e |- ( ph -> C e. CC ) $.
  rmblg.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( The outer map in the square-root correction is holomorphic on the disk.
    $)
  rmblghol $p |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D ( y e.
    ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) - y )
    / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) ) ) $=
    wph vy cC ccj cfv cR csqrt cfv wph cR rmblg.1 rmblg.2 rmblg.3 rmrtsqre wph
      cc0 cR csqrt cfv wph 0red wph cR rmblg.1 rmblg.2 rmblg.3 rmrtsqre wph cR
      rmblg.1 rmblg.2 rmblg.3 rmrtsqpos ltled wph cR rmblg.1 rmblg.2 rmblg.3
      rmrtsqlt wph cC rmblg.4 cjcld rmblmhol $.
  $( The outer map takes the disk into itself. $)
  rmblgf $p |- ( ph -> ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * ` C )
    x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) : ( 0 (
    ball ` ( abs o. - ) ) 1 ) --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin
      co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cc0 c1 cabs
      cmin ccom cbl cfv co wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa
      cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin
      co cdiv co cmul co cc wcel cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR
      csqrt cfv vy cv cmul co cmin co cdiv co cmul co cabs cfv c1 clt wbr cC
      ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co
      cdiv co cmul co cc0 c1 cabs cmin ccom cbl cfv co wcel wph vy cv cc0 c1
      cabs cmin ccom cbl cfv co wcel wa cC ccj cfv cR csqrt cfv vy cv cmin co
      c1 cR csqrt cfv vy cv cmul co cmin co cdiv co wph cC ccj cfv cc wcel vy
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cC rmblg.4 cjcld adantr wph
      vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cR csqrt cfv vy cv wph cR
      csqrt cfv cr wcel vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cR
      rmblg.1 rmblg.2 rmblg.3 rmrtsqre adantr wph cc0 cR csqrt cfv cle wbr vy
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cc0 cR csqrt cfv wph 0red
      wph cR rmblg.1 rmblg.2 rmblg.3 rmrtsqre wph cR rmblg.1 rmblg.2 rmblg.3
      rmrtsqpos ltled adantr wph cR csqrt cfv c1 clt wbr vy cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wph cR rmblg.1 rmblg.2 rmblg.3 rmrtsqlt adantr
      wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vy cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel vy cv cc wcel wph vy cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel simpr vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv
      cc wcel vy cv cabs cfv c1 clt wbr vy cv rmdkbel simplbi syl wph vy cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wa vy cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel vy cv cabs cfv c1 clt wbr wph vy cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel simpr vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv
      cc wcel vy cv cabs cfv c1 clt wbr vy cv rmdkbel simprbi syl rmmbcl
      mulcld wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cC ccj cfv cR
      csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      wph cC ccj cfv cc wcel vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph
      cC rmblg.4 cjcld adantr wph cC ccj cfv cabs cfv c1 wceq vy cv cc0 c1
      cabs cmin ccom cbl cfv co wcel wph cC ccj cfv cabs cfv cC cabs cfv c1
      wph cC rmblg.4 abscjd rmblg.5 eqtrd adantr wph vy cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel wa cR csqrt cfv vy cv wph cR csqrt cfv cr wcel vy
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cR rmblg.1 rmblg.2 rmblg.3
      rmrtsqre adantr wph cc0 cR csqrt cfv cle wbr vy cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wph cc0 cR csqrt cfv wph 0red wph cR rmblg.1 rmblg.2
      rmblg.3 rmrtsqre wph cR rmblg.1 rmblg.2 rmblg.3 rmrtsqpos ltled adantr
      wph cR csqrt cfv c1 clt wbr vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      wph cR rmblg.1 rmblg.2 rmblg.3 rmrtsqlt adantr wph vy cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vy cv cc wcel wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vy
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cc wcel vy cv cabs cfv c1
      clt wbr vy cv rmdkbel simplbi syl wph vy cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel wa vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cabs
      cfv c1 clt wbr wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vy
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cc wcel vy cv cabs cfv c1
      clt wbr vy cv rmdkbel simprbi syl rmmbcl wph vy cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa cR csqrt cfv vy cv wph cR csqrt cfv cr wcel vy cv cc0
      c1 cabs cmin ccom cbl cfv co wcel wph cR rmblg.1 rmblg.2 rmblg.3
      rmrtsqre adantr wph cc0 cR csqrt cfv cle wbr vy cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wph cc0 cR csqrt cfv wph 0red wph cR rmblg.1 rmblg.2
      rmblg.3 rmrtsqre wph cR rmblg.1 rmblg.2 rmblg.3 rmrtsqpos ltled adantr
      wph cR csqrt cfv c1 clt wbr vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      wph cR rmblg.1 rmblg.2 rmblg.3 rmrtsqlt adantr wph vy cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vy cv cc wcel wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vy
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cc wcel vy cv cabs cfv c1
      clt wbr vy cv rmdkbel simplbi syl wph vy cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel wa vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cabs
      cfv c1 clt wbr wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vy
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cc wcel vy cv cabs cfv c1
      clt wbr vy cv rmdkbel simprbi syl rmmob rmblrtlt cC ccj cfv cR csqrt cfv
      vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co
      rmdkbel sylanbrc fmpttd $.
  $d y Z $.
  rmblg.z $e |- ( ph -> Z e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  $( Evaluation of the outer map at a disk point. $)
  rmblgfv $p |- ( ph -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * ` C
    ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) ` Z ) =
    ( ( * ` C ) x. ( ( ( sqrt ` R ) - Z ) / ( 1 - ( ( sqrt ` R ) x. Z ) ) ) )
    ) $=
    wph vy cZ cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul
      co cmin co cdiv co cmul co cC ccj cfv cR csqrt cfv cZ cmin co c1 cR
      csqrt cfv cZ cmul co cmin co cdiv co cmul co cc0 c1 cabs cmin ccom cbl
      cfv co vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv
      cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cc vy
      cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co
      c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt eqid wph vy
      cv cZ wceq wa cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co
      cmin co cdiv co cR csqrt cfv cZ cmin co c1 cR csqrt cfv cZ cmul co cmin
      co cdiv co cC ccj cfv cmul wph vy cv cZ wceq wa cR csqrt cfv vy cv cmin
      co cR csqrt cfv cZ cmin co c1 cR csqrt cfv vy cv cmul co cmin co c1 cR
      csqrt cfv cZ cmul co cmin co cdiv wph vy cv cZ wceq wa vy cv cZ cR csqrt
      cfv cmin wph vy cv cZ wceq simpr oveq2d wph vy cv cZ wceq wa cR csqrt
      cfv vy cv cmul co cR csqrt cfv cZ cmul co c1 cmin wph vy cv cZ wceq wa
      vy cv cZ cR csqrt cfv cmul wph vy cv cZ wceq simpr oveq2d oveq2d oveq12d
      oveq2d rmblg.z wph cC ccj cfv cR csqrt cfv cZ cmin co c1 cR csqrt cfv cZ
      cmul co cmin co cdiv co wph cC rmblg.4 cjcld wph cR csqrt cfv cZ wph cR
      rmblg.1 rmblg.2 rmblg.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red wph cR
      rmblg.1 rmblg.2 rmblg.3 rmrtsqre wph cR rmblg.1 rmblg.2 rmblg.3
      rmrtsqpos ltled wph cR rmblg.1 rmblg.2 rmblg.3 rmrtsqlt wph cZ cc0 c1
      cabs cmin ccom cbl cfv co wcel cZ cc wcel rmblg.z cZ cc0 c1 cabs cmin
      ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr cZ rmdkbel
      simplbi syl wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cabs cfv c1
      clt wbr rmblg.z cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ
      cabs cfv c1 clt wbr cZ rmdkbel simprbi syl rmmbcl mulcld fvmptd2 $.
$}

${
  $d y ph $.
  $d y R $.
  $d y C $.
  rmblgs.1 $e |- ( ph -> R e. RR ) $.
  rmblgs.2 $e |- ( ph -> 0 < R ) $.
  rmblgs.3 $e |- ( ph -> R < 1 ) $.
  rmblgs.4 $e |- ( ph -> C e. CC ) $.
  rmblgs.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( The outer map sends the positive root of the radius to zero. $)
  rmblgs0 $p |- ( ph -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * ` C
    ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) ` ( sqrt
    ` R ) ) = 0 ) $=
    wph cR csqrt cfv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt
      cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co
      cmpt cfv cC ccj cfv cR csqrt cfv cR csqrt cfv cmin co c1 cR csqrt cfv cR
      csqrt cfv cmul co cmin co cdiv co cmul co cc0 wph vy cC cR cR csqrt cfv
      rmblgs.1 rmblgs.2 rmblgs.3 rmblgs.4 rmblgs.5 wph cR csqrt cfv cc wcel cR
      csqrt cfv cabs cfv c1 clt wbr cR csqrt cfv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wph cR csqrt cfv wph cR rmblgs.1 rmblgs.2 rmblgs.3 rmrtsqre
      recnd wph cR csqrt cfv cabs cfv cR csqrt cfv c1 clt wph cR csqrt cfv wph
      cR rmblgs.1 rmblgs.2 rmblgs.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red wph
      cR rmblgs.1 rmblgs.2 rmblgs.3 rmrtsqre wph cR rmblgs.1 rmblgs.2 rmblgs.3
      rmrtsqpos ltled absidd wph cR rmblgs.1 rmblgs.2 rmblgs.3 rmrtsqlt
      eqbrtrd cR csqrt cfv rmdkbel sylanbrc rmblgfv wph cC cR rmblgs.1
      rmblgs.2 rmblgs.3 rmblgs.4 rmblgs.5 rmmbq0 eqtrd $.
$}

${
  $d x y $.
  $d x ph $.
  $d y ph $.
  $d x C $.
  $d x R $.
  $d y C $.
  $d y R $.
  $d x H $.
  $d y H $.
  $d x A $.
  $d y A $.
  rmblqsrc.1 $e |- ( ph -> R e. RR ) $.
  rmblqsrc.2 $e |- ( ph -> 0 < R ) $.
  rmblqsrc.3 $e |- ( ph -> R < 1 ) $.
  rmblqsrc.4 $e |- ( ph -> C e. CC ) $.
  rmblqsrc.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblqsrc.6 $e |- ( ph -> A C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmblqsrc.7 $e |- ( ph -> H : A --> CC ) $.
  rmblq.sq $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( ( R - ( C x. x )
    ) / ( 1 - ( R x. ( C x. x ) ) ) ) ) $.
  $( Every chosen square root in the correction takes values in the open disk.
    $)
  rmblqroot $p |- ( ph -> H : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph cH cA wfn vx cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cA
      wral wa cA cc0 c1 cabs cmin ccom cbl cfv co cH wf wph cH cA wfn vx cv cH
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cA wral wph cA cc cH
      rmblqsrc.7 ffnd wph vx cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cA wph vx cv cA wcel wa vx cv cH cfv cc wcel vx cv cH cfv cabs cfv c1
      clt wbr vx cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cA cc vx
      cv cH rmblqsrc.7 ffvelcdmda wph vx cv cA wcel wa cC cR vx cv vx cv cH
      cfv wph cR cr wcel vx cv cA wcel rmblqsrc.1 adantr wph cc0 cR clt wbr vx
      cv cA wcel rmblqsrc.2 adantr wph cR c1 clt wbr vx cv cA wcel rmblqsrc.3
      adantr wph cC cc wcel vx cv cA wcel rmblqsrc.4 adantr wph cC cabs cfv c1
      wceq vx cv cA wcel rmblqsrc.5 adantr wph vx cv cA wcel wa vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel vx cv cc wcel wph cA cc0 c1 cabs cmin
      ccom cbl cfv co vx cv rmblqsrc.6 sselda vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr vx cv rmdkbel
      simplbi syl wph vx cv cA wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel vx cv cabs cfv c1 clt wbr wph cA cc0 c1 cabs cmin ccom cbl cfv co
      vx cv rmblqsrc.6 sselda vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vx
      cv cc wcel vx cv cabs cfv c1 clt wbr vx cv rmdkbel simprbi syl wph cA cc
      vx cv cH rmblqsrc.7 ffvelcdmda rmblq.sq rmmbroot vx cv cH cfv rmdkbel
      sylanbrc ralrimiva jca vx cA cc0 c1 cabs cmin ccom cbl cfv co cH ffnfv
      sylibr $.
  $( The corrected map takes values in the disk. $)
  rmblqf $p |- ( ph -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * ` C
    ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) o. H ) :
    A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co
      vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin
      co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH wph vy
      cC cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblgf wph
      vx cA cC cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5
      rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblqroot fcod $.
  $( Evaluation of the composite correction at each source point. $)
  rmblqval $p |- ( ( ph /\ x e. A ) -> ( ( ( y e. ( 0 ( ball ` ( abs o. - ) )
    1 ) |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y
    ) ) ) ) ) o. H ) ` x ) = ( ( * ` C ) x. ( ( ( sqrt ` R ) - ( H ` x ) ) / (
    1 - ( ( sqrt ` R ) x. ( H ` x ) ) ) ) ) ) $=
    wph vx cv cA wcel wa vx cv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv
      cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cH ccom cfv vx cv cH cfv vy cc0 c1 cabs cmin ccom cbl cfv
      co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co
      cmin co cdiv co cmul co cmpt cfv cC ccj cfv cR csqrt cfv vx cv cH cfv
      cmin co c1 cR csqrt cfv vx cv cH cfv cmul co cmin co cdiv co cmul co wph
      vx cv cA wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co vx cv vy cc0 c1
      cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR
      csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH wph cA cc0 c1
      cabs cmin ccom cbl cfv co cH wf vx cv cA wcel wph vx cA cC cR cH
      rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblqsrc.6
      rmblqsrc.7 rmblq.sq rmblqroot adantr wph vx cv cA wcel simpr fvco3d wph
      vx cv cA wcel wa vy cC cR vx cv cH cfv wph cR cr wcel vx cv cA wcel
      rmblqsrc.1 adantr wph cc0 cR clt wbr vx cv cA wcel rmblqsrc.2 adantr wph
      cR c1 clt wbr vx cv cA wcel rmblqsrc.3 adantr wph cC cc wcel vx cv cA
      wcel rmblqsrc.4 adantr wph cC cabs cfv c1 wceq vx cv cA wcel rmblqsrc.5
      adantr wph vx cv cA wcel wa vx cv cH cfv cc wcel vx cv cH cfv cabs cfv
      c1 clt wbr vx cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cA cc
      vx cv cH rmblqsrc.7 ffvelcdmda wph vx cv cA wcel wa cC cR vx cv vx cv cH
      cfv wph cR cr wcel vx cv cA wcel rmblqsrc.1 adantr wph cc0 cR clt wbr vx
      cv cA wcel rmblqsrc.2 adantr wph cR c1 clt wbr vx cv cA wcel rmblqsrc.3
      adantr wph cC cc wcel vx cv cA wcel rmblqsrc.4 adantr wph cC cabs cfv c1
      wceq vx cv cA wcel rmblqsrc.5 adantr wph vx cv cA wcel wa vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel vx cv cc wcel wph cA cc0 c1 cabs cmin
      ccom cbl cfv co vx cv rmblqsrc.6 sselda vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr vx cv rmdkbel
      simplbi syl wph vx cv cA wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel vx cv cabs cfv c1 clt wbr wph cA cc0 c1 cabs cmin ccom cbl cfv co
      vx cv rmblqsrc.6 sselda vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vx
      cv cc wcel vx cv cabs cfv c1 clt wbr vx cv rmdkbel simprbi syl wph cA cc
      vx cv cH rmblqsrc.7 ffvelcdmda rmblq.sq rmmbroot vx cv cH cfv rmdkbel
      sylanbrc rmblgfv eqtrd $.
  $( Applying the Blaschke map erases the choice of square root. $)
  rmblqpt $p |- ( ( ph /\ x e. A ) -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 )
    |-> ( y x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. y ) ) / ( 1
    - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. y ) ) ) ) ) ) ` ( ( (
    y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) -
    y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) o. H ) ` x ) ) = x ) $=
    wph vx cv cA wcel wa vx cv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv
      cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cH ccom cfv vy cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmin co c1 c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmul co
      cmin co cdiv co cmul co cmpt cfv cC ccj cfv cR csqrt cfv vx cv cH cfv
      cmin co c1 cR csqrt cfv vx cv cH cfv cmul co cmin co cdiv co cmul co vy
      cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co
      cmpt cfv cC ccj cfv cR csqrt cfv vx cv cH cfv cmin co c1 cR csqrt cfv vx
      cv cH cfv cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cC ccj cfv cR csqrt cfv vx cv cH cfv cmin co c1 cR
      csqrt cfv vx cv cH cfv cmul co cmin co cdiv co cmul co cmul co cmin co
      c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt
      cfv vx cv cH cfv cmin co c1 cR csqrt cfv vx cv cH cfv cmul co cmin co
      cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co vx cv wph vx cv
      cA wcel wa vx cv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt
      cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co
      cmpt cH ccom cfv cC ccj cfv cR csqrt cfv vx cv cH cfv cmin co c1 cR
      csqrt cfv vx cv cH cfv cmul co cmin co cdiv co cmul co vy cc0 c1 cabs
      cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co cmpt wph vx vy
      cA cC cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5
      rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblqval fveq2d wph vx cv cA wcel wa vy
      cC c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC ccj cfv cR csqrt
      cfv vx cv cH cfv cmin co c1 cR csqrt cfv vx cv cH cfv cmul co cmin co
      cdiv co cmul co wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cr
      wcel vx cv cA wcel wph cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrtre adantr
      wph cc0 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cle wbr vx cv cA
      wcel wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR
      rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrtrp rpge0d adantr wph c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co c1 clt wbr vx cv cA wcel wph cR
      rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrate adantr wph cC cc wcel vx cv cA
      wcel rmblqsrc.4 adantr wph cC cabs cfv c1 wceq vx cv cA wcel rmblqsrc.5
      adantr wph vx cv cA wcel wa vx cv vy cc0 c1 cabs cmin ccom cbl cfv co cC
      ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co
      cdiv co cmul co cmpt cH ccom cfv cC ccj cfv cR csqrt cfv vx cv cH cfv
      cmin co c1 cR csqrt cfv vx cv cH cfv cmul co cmin co cdiv co cmul co cc0
      c1 cabs cmin ccom cbl cfv co wph vx vy cA cC cR cH rmblqsrc.1 rmblqsrc.2
      rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblqval
      wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv vy cc0 c1 cabs cmin ccom
      cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv
      cmul co cmin co cdiv co cmul co cmpt cH ccom wph vx vy cA cC cR cH
      rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblqsrc.6
      rmblqsrc.7 rmblq.sq rmblqf ffvelcdmda eqeltrrd rmblfv wph vx cv cA wcel
      wa cC cR vx cv vx cv cH cfv wph cR cr wcel vx cv cA wcel rmblqsrc.1
      adantr wph cc0 cR clt wbr vx cv cA wcel rmblqsrc.2 adantr wph cR c1 clt
      wbr vx cv cA wcel rmblqsrc.3 adantr wph cC cc wcel vx cv cA wcel
      rmblqsrc.4 adantr wph cC cabs cfv c1 wceq vx cv cA wcel rmblqsrc.5
      adantr wph vx cv cA wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cc wcel wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv rmblqsrc.6
      sselda vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cc wcel vx cv
      cabs cfv c1 clt wbr vx cv rmdkbel simplbi syl wph vx cv cA wcel wa vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cabs cfv c1 clt wbr wph cA
      cc0 c1 cabs cmin ccom cbl cfv co vx cv rmblqsrc.6 sselda vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr
      vx cv rmdkbel simprbi syl wph cA cc vx cv cH rmblqsrc.7 ffvelcdmda
      rmblq.sq rmmbri 3eqtrd $.
  $( As functions the Blaschke map composed with the chosen lift is the
    identity on the source. $)
  rmblqri $p |- ( ph -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( y x. (
    ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. y ) ) / ( 1 - ( ( ( 2 x.
    ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. y ) ) ) ) ) ) o. ( ( y e. ( 0 (
    ball ` ( abs o. - ) ) 1 ) |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) - y ) / ( 1
    - ( ( sqrt ` R ) x. y ) ) ) ) ) o. H ) ) = ( _I |` A ) ) $=
    wph vy cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co
      cmpt vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv
      cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH
      ccom ccom vx cA vx cv cmpt cid cA cres wph vy cc0 c1 cabs cmin ccom cbl
      cfv co vy cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv
      cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy
      cv cmul co cmul co cmin co cdiv co cmul co cmpt vy cc0 c1 cabs cmin ccom
      cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv
      cmul co cmin co cdiv co cmul co cmpt cH ccom ccom vx cA vx cv vy cc0 c1
      cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR
      csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH ccom cfv vy cc0
      c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co cmpt
      cfv cmpt vx cA vx cv cmpt wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1
      cabs cmin ccom cbl cfv co vy cc0 c1 cabs cmin ccom cbl cfv co vy cv c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmin co c1
      c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmul co
      cmin co cdiv co cmul co cmpt wf cA cc0 c1 cabs cmin ccom cbl cfv co vy
      cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co
      c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH ccom wf vy
      cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co
      cmpt vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv
      cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH
      ccom ccom vx cA vx cv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR
      csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cH ccom cfv vy cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmin co c1 c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmul co
      cmin co cdiv co cmul co cmpt cfv cmpt wceq wph vy cC c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co wph cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3
      rmrtre wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR
      rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrtrp rpge0d wph cR rmblqsrc.1
      rmblqsrc.2 rmblqsrc.3 rmrate rmblqsrc.4 rmblqsrc.5 rmblf wph vx vy cA cC
      cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblqsrc.6
      rmblqsrc.7 rmblq.sq rmblqf vx vy cc0 c1 cabs cmin ccom cbl cfv co vy cv
      c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmin co
      c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmul
      co cmin co cdiv co cmul co cmpt vy cc0 c1 cabs cmin ccom cbl cfv co cC
      ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co
      cdiv co cmul co cmpt cH ccom cA cc0 c1 cabs cmin ccom cbl cfv co cc0 c1
      cabs cmin ccom cbl cfv co fcompt syl2anc wph vx cA vx cv vy cc0 c1 cabs
      cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt
      cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH ccom cfv vy cc0 c1
      cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co cmpt cfv vx
      cv wph vx vy cA cC cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4
      rmblqsrc.5 rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblqpt mpteq2dva eqtrd cid cA
      cres vx cA vx cv cmpt wceq wph vx cA mptresid a1i eqtr4d $.
  $( The chosen lift is one-to-one. $)
  rmblqinj $p |- ( ph -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * `
    C ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) o. H )
    : A -1-1-> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co vy cc0 c1 cabs cmin ccom cbl cfv
      co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co
      cmin co cdiv co cmul co cmpt cH ccom wf vy cc0 c1 cabs cmin ccom cbl cfv
      co vy cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co
      cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul
      co cmul co cmin co cdiv co cmul co cmpt vy cc0 c1 cabs cmin ccom cbl cfv
      co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co
      cmin co cdiv co cmul co cmpt cH ccom ccom cid cA cres wceq cA cc0 c1
      cabs cmin ccom cbl cfv co vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv
      cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cH ccom wf1 wph vx vy cA cC cR cH rmblqsrc.1 rmblqsrc.2
      rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblqf
      wph vx vy cA cC cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4
      rmblqsrc.5 rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblqri cA cc0 c1 cabs cmin
      ccom cbl cfv co vy cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmul co cmin
      co cdiv co cmul co cmpt vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv
      cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cH ccom fcof1 syl2anc $.
  rmblq.hol $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  $( A holomorphic square root gives a holomorphic correction by composition.
    $)
  rmblqhol $p |- ( ph -> A C_ dom ( CC _D ( ( y e. ( 0 ( ball ` ( abs o. - ) )
    1 ) |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y
    ) ) ) ) ) o. H ) ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co
      cH vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv
      cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt wph
      vx cA cC cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5
      rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblqroot wph vy cC cR rmblqsrc.1
      rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblgf rmblq.hol wph vy cC
      cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblghol
      rmancomp $.
  $( The derivative of this holomorphic inverse branch never vanishes. $)
  rmblqnz $p |- ( ph -> -. 0 e. ran ( CC _D ( ( y e. ( 0 ( ball ` ( abs o. - )
    ) 1 ) |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x.
    y ) ) ) ) ) o. H ) ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co
      vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin
      co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH ccom vy
      cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co
      cmpt wph vx vy cA cC cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4
      rmblqsrc.5 rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblqf wph vy cC c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co wph cR rmblqsrc.1 rmblqsrc.2
      rmblqsrc.3 rmrtre wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph
      cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrtrp rpge0d wph cR rmblqsrc.1
      rmblqsrc.2 rmblqsrc.3 rmrate rmblqsrc.4 rmblqsrc.5 rmblf wph vx vy cA cC
      cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblqsrc.6
      rmblqsrc.7 rmblq.sq rmblq.hol rmblqhol wph vy cC c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co wph cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrtre
      wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmblqsrc.1
      rmblqsrc.2 rmblqsrc.3 rmrtrp rpge0d wph cR rmblqsrc.1 rmblqsrc.2
      rmblqsrc.3 rmrate rmblqsrc.4 rmblqsrc.5 rmblhol wph vx vy cA cC cR cH
      rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblqsrc.6
      rmblqsrc.7 rmblq.sq rmblqri rmblnz $.
  rmblqbase.1 $e |- ( ph -> 0 e. A ) $.
  rmblqbase.2 $e |- ( ph -> ( H ` 0 ) = ( sqrt ` R ) ) $.
  $( The positive root at the base point normalizes the correction. $)
  rmblq0 $p |- ( ph -> ( ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * `
    C ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) o. H )
    ` 0 ) = 0 ) $=
    wph cc0 vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv
      cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH
      ccom cfv cc0 cH cfv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR
      csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cfv cR csqrt cfv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj
      cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co
      cdiv co cmul co cmpt cfv cc0 wph cA cc0 c1 cabs cmin ccom cbl cfv co cc0
      vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin
      co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH wph vx
      cA cC cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5
      rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblqroot rmblqbase.1 fvco3d wph cc0 cH
      cfv cR csqrt cfv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt
      cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co
      cmpt rmblqbase.2 fveq2d wph vy cC cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3
      rmblqsrc.4 rmblqsrc.5 rmblgs0 3eqtrd $.
  $( The normalized inverse branch has the reciprocal derivative at the
    origin. $)
  rmblqd $p |- ( ph -> ( ( CC _D ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |->
    ( ( * ` C ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) )
    ) o. H ) ) ` 0 ) = ( 1 / ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cc0 c1 cabs cmin ccom cbl cfv co vy cc0 c1 cabs cmin
      ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy
      cv cmul co cmin co cdiv co cmul co cmpt cH ccom vy cc0 c1 cabs cmin ccom
      cbl cfv co vy cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv
      cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy
      cv cmul co cmul co cmin co cdiv co cmul co cmpt cc0 wph vx vy cA cC cR
      cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblqsrc.6
      rmblqsrc.7 rmblq.sq rmblqf wph vy cC c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co wph cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrtre wph c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmblqsrc.1 rmblqsrc.2
      rmblqsrc.3 rmrtrp rpge0d wph cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrate
      rmblqsrc.4 rmblqsrc.5 rmblf wph vx vy cA cC cR cH rmblqsrc.1 rmblqsrc.2
      rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblqsrc.6 rmblqsrc.7 rmblq.sq
      rmblq.hol rmblqhol wph vy cC c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co wph cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrtre wph c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co wph cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3
      rmrtrp rpge0d wph cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrate rmblqsrc.4
      rmblqsrc.5 rmblhol wph vx vy cA cC cR cH rmblqsrc.1 rmblqsrc.2
      rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblqri
      rmblqbase.1 wph vx vy cA cC cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3
      rmblqsrc.4 rmblqsrc.5 rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblq.hol
      rmblqbase.1 rmblqbase.2 rmblq0 wph vy cC cR rmblqsrc.1 rmblqsrc.2
      rmblqsrc.3 rmblqsrc.4 rmblqsrc.5 rmbldvb wph cR rmblqsrc.1 rmblqsrc.2
      rmblqsrc.3 rmrtrp rmblrecdv $.
  $( The actual complex derivative of the inverse branch is greater than one
    at zero. $)
  rmblqgt $p |- ( ph -> 1 < ( ( CC _D ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 )
    |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y ) )
    ) ) ) o. H ) ) ` 0 ) ) $=
    wph c1 c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cdiv co cc0 cc vy
      cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co
      c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH ccom cdv
      co cfv clt wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co c1 clt wbr
      c1 c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cdiv co clt wbr wph
      cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrate wph c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co wph cR rmblqsrc.1 rmblqsrc.2 rmblqsrc.3 rmrtrp
      reclt1d mpbid wph vx vy cA cC cR cH rmblqsrc.1 rmblqsrc.2 rmblqsrc.3
      rmblqsrc.4 rmblqsrc.5 rmblqsrc.6 rmblqsrc.7 rmblq.sq rmblq.hol
      rmblqbase.1 rmblqbase.2 rmblqd breqtrrd $.
$}

${
  $d x y $.
  $d x ph $.
  $d y ph $.
  $d x C $.
  $d x R $.
  $d y C $.
  $d y R $.
  $d x H $.
  $d y H $.
  $d x A $.
  $d y A $.
  $d x F $.
  $d y F $.
  rmblxsrc.1 $e |- ( ph -> R e. RR ) $.
  rmblxsrc.2 $e |- ( ph -> 0 < R ) $.
  rmblxsrc.3 $e |- ( ph -> R < 1 ) $.
  rmblxsrc.4 $e |- ( ph -> C e. CC ) $.
  rmblxsrc.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblxsrc.6 $e |- ( ph -> F : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmblxsrc.7 $e |- ( ph -> H : A --> CC ) $.
  rmblx.sq $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( ( R - ( C x. ( F
    ` x ) ) ) / ( 1 - ( R x. ( C x. ( F ` x ) ) ) ) ) ) $.
  $( Every chosen square root in the correction takes values in the open disk.
    $)
  rmblxroot $p |- ( ph -> H : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph cH cA wfn vx cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cA
      wral wa cA cc0 c1 cabs cmin ccom cbl cfv co cH wf wph cH cA wfn vx cv cH
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cA wral wph cA cc cH
      rmblxsrc.7 ffnd wph vx cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cA wph vx cv cA wcel wa vx cv cH cfv cc wcel vx cv cH cfv cabs cfv c1
      clt wbr vx cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cA cc vx
      cv cH rmblxsrc.7 ffvelcdmda wph vx cv cA wcel wa cC cR vx cv cF cfv vx
      cv cH cfv wph cR cr wcel vx cv cA wcel rmblxsrc.1 adantr wph cc0 cR clt
      wbr vx cv cA wcel rmblxsrc.2 adantr wph cR c1 clt wbr vx cv cA wcel
      rmblxsrc.3 adantr wph cC cc wcel vx cv cA wcel rmblxsrc.4 adantr wph cC
      cabs cfv c1 wceq vx cv cA wcel rmblxsrc.5 adantr wph vx cv cA wcel wa vx
      cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel wph
      cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF rmblxsrc.6 ffvelcdmda vx cv
      cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel vx cv
      cF cfv cabs cfv c1 clt wbr vx cv cF cfv rmdkbel simplbi syl wph vx cv cA
      wcel wa vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv
      cabs cfv c1 clt wbr wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF
      rmblxsrc.6 ffvelcdmda vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cF cfv cc wcel vx cv cF cfv cabs cfv c1 clt wbr vx cv cF cfv
      rmdkbel simprbi syl wph cA cc vx cv cH rmblxsrc.7 ffvelcdmda rmblx.sq
      rmmbroot vx cv cH cfv rmdkbel sylanbrc ralrimiva jca vx cA cc0 c1 cabs
      cmin ccom cbl cfv co cH ffnfv sylibr $.
  $( The corrected map takes values in the disk. $)
  rmblxf $p |- ( ph -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * ` C
    ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) o. H ) :
    A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co
      vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin
      co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH wph vy
      cC cR rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5 rmblgf wph
      vx cA cC cR cF cH rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5
      rmblxsrc.6 rmblxsrc.7 rmblx.sq rmblxroot fcod $.
  $( Evaluation of the composite correction at each source point. $)
  rmblxval $p |- ( ( ph /\ x e. A ) -> ( ( ( y e. ( 0 ( ball ` ( abs o. - ) )
    1 ) |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y
    ) ) ) ) ) o. H ) ` x ) = ( ( * ` C ) x. ( ( ( sqrt ` R ) - ( H ` x ) ) / (
    1 - ( ( sqrt ` R ) x. ( H ` x ) ) ) ) ) ) $=
    wph vx cv cA wcel wa vx cv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv
      cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cH ccom cfv vx cv cH cfv vy cc0 c1 cabs cmin ccom cbl cfv
      co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co
      cmin co cdiv co cmul co cmpt cfv cC ccj cfv cR csqrt cfv vx cv cH cfv
      cmin co c1 cR csqrt cfv vx cv cH cfv cmul co cmin co cdiv co cmul co wph
      vx cv cA wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co vx cv vy cc0 c1
      cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR
      csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH wph cA cc0 c1
      cabs cmin ccom cbl cfv co cH wf vx cv cA wcel wph vx cA cC cR cF cH
      rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5 rmblxsrc.6
      rmblxsrc.7 rmblx.sq rmblxroot adantr wph vx cv cA wcel simpr fvco3d wph
      vx cv cA wcel wa vy cC cR vx cv cH cfv wph cR cr wcel vx cv cA wcel
      rmblxsrc.1 adantr wph cc0 cR clt wbr vx cv cA wcel rmblxsrc.2 adantr wph
      cR c1 clt wbr vx cv cA wcel rmblxsrc.3 adantr wph cC cc wcel vx cv cA
      wcel rmblxsrc.4 adantr wph cC cabs cfv c1 wceq vx cv cA wcel rmblxsrc.5
      adantr wph vx cv cA wcel wa vx cv cH cfv cc wcel vx cv cH cfv cabs cfv
      c1 clt wbr vx cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cA cc
      vx cv cH rmblxsrc.7 ffvelcdmda wph vx cv cA wcel wa cC cR vx cv cF cfv
      vx cv cH cfv wph cR cr wcel vx cv cA wcel rmblxsrc.1 adantr wph cc0 cR
      clt wbr vx cv cA wcel rmblxsrc.2 adantr wph cR c1 clt wbr vx cv cA wcel
      rmblxsrc.3 adantr wph cC cc wcel vx cv cA wcel rmblxsrc.4 adantr wph cC
      cabs cfv c1 wceq vx cv cA wcel rmblxsrc.5 adantr wph vx cv cA wcel wa vx
      cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel wph
      cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF rmblxsrc.6 ffvelcdmda vx cv
      cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel vx cv
      cF cfv cabs cfv c1 clt wbr vx cv cF cfv rmdkbel simplbi syl wph vx cv cA
      wcel wa vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv
      cabs cfv c1 clt wbr wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF
      rmblxsrc.6 ffvelcdmda vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cF cfv cc wcel vx cv cF cfv cabs cfv c1 clt wbr vx cv cF cfv
      rmdkbel simprbi syl wph cA cc vx cv cH rmblxsrc.7 ffvelcdmda rmblx.sq
      rmmbroot vx cv cH cfv rmdkbel sylanbrc rmblgfv eqtrd $.
  $( Applying the Blaschke map erases the choice of square root. $)
  rmblxpt $p |- ( ( ph /\ x e. A ) -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 )
    |-> ( y x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. y ) ) / ( 1
    - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. y ) ) ) ) ) ) ` ( ( (
    y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) -
    y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) o. H ) ` x ) ) = ( F ` x ) ) $=
    wph vx cv cA wcel wa vx cv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv
      cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cH ccom cfv vy cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmin co c1 c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmul co
      cmin co cdiv co cmul co cmpt cfv cC ccj cfv cR csqrt cfv vx cv cH cfv
      cmin co c1 cR csqrt cfv vx cv cH cfv cmul co cmin co cdiv co cmul co vy
      cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co
      cmpt cfv cC ccj cfv cR csqrt cfv vx cv cH cfv cmin co c1 cR csqrt cfv vx
      cv cH cfv cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cC ccj cfv cR csqrt cfv vx cv cH cfv cmin co c1 cR
      csqrt cfv vx cv cH cfv cmul co cmin co cdiv co cmul co cmul co cmin co
      c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt
      cfv vx cv cH cfv cmin co c1 cR csqrt cfv vx cv cH cfv cmul co cmin co
      cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co vx cv cF cfv wph
      vx cv cA wcel wa vx cv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR
      csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cH ccom cfv cC ccj cfv cR csqrt cfv vx cv cH cfv cmin co c1
      cR csqrt cfv vx cv cH cfv cmul co cmin co cdiv co cmul co vy cc0 c1 cabs
      cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co cmpt wph vx vy
      cA cC cR cF cH rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5
      rmblxsrc.6 rmblxsrc.7 rmblx.sq rmblxval fveq2d wph vx cv cA wcel wa vy
      cC c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC ccj cfv cR csqrt
      cfv vx cv cH cfv cmin co c1 cR csqrt cfv vx cv cH cfv cmul co cmin co
      cdiv co cmul co wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cr
      wcel vx cv cA wcel wph cR rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmrtre adantr
      wph cc0 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cle wbr vx cv cA
      wcel wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR
      rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmrtrp rpge0d adantr wph c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co c1 clt wbr vx cv cA wcel wph cR
      rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmrate adantr wph cC cc wcel vx cv cA
      wcel rmblxsrc.4 adantr wph cC cabs cfv c1 wceq vx cv cA wcel rmblxsrc.5
      adantr wph vx cv cA wcel wa vx cv vy cc0 c1 cabs cmin ccom cbl cfv co cC
      ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co
      cdiv co cmul co cmpt cH ccom cfv cC ccj cfv cR csqrt cfv vx cv cH cfv
      cmin co c1 cR csqrt cfv vx cv cH cfv cmul co cmin co cdiv co cmul co cc0
      c1 cabs cmin ccom cbl cfv co wph vx vy cA cC cR cF cH rmblxsrc.1
      rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5 rmblxsrc.6 rmblxsrc.7
      rmblx.sq rmblxval wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv vy cc0
      c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR
      csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH ccom wph vx vy
      cA cC cR cF cH rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5
      rmblxsrc.6 rmblxsrc.7 rmblx.sq rmblxf ffvelcdmda eqeltrrd rmblfv wph vx
      cv cA wcel wa cC cR vx cv cF cfv vx cv cH cfv wph cR cr wcel vx cv cA
      wcel rmblxsrc.1 adantr wph cc0 cR clt wbr vx cv cA wcel rmblxsrc.2
      adantr wph cR c1 clt wbr vx cv cA wcel rmblxsrc.3 adantr wph cC cc wcel
      vx cv cA wcel rmblxsrc.4 adantr wph cC cabs cfv c1 wceq vx cv cA wcel
      rmblxsrc.5 adantr wph vx cv cA wcel wa vx cv cF cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vx cv cF cfv cc wcel wph cA cc0 c1 cabs cmin ccom
      cbl cfv co vx cv cF rmblxsrc.6 ffvelcdmda vx cv cF cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vx cv cF cfv cc wcel vx cv cF cfv cabs cfv c1 clt
      wbr vx cv cF cfv rmdkbel simplbi syl wph vx cv cA wcel wa vx cv cF cfv
      cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cabs cfv c1 clt wbr
      wph cA cc0 c1 cabs cmin ccom cbl cfv co vx cv cF rmblxsrc.6 ffvelcdmda
      vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cF cfv cc wcel
      vx cv cF cfv cabs cfv c1 clt wbr vx cv cF cfv rmdkbel simprbi syl wph cA
      cc vx cv cH rmblxsrc.7 ffvelcdmda rmblx.sq rmmbri 3eqtrd $.
  $( The composition of the Blaschke map with the corrected map recovers the
    original map. $)
  rmblxri $p |- ( ph -> ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( y x. (
    ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. y ) ) / ( 1 - ( ( ( 2 x.
    ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. y ) ) ) ) ) ) o. ( ( y e. ( 0 (
    ball ` ( abs o. - ) ) 1 ) |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) - y ) / ( 1
    - ( ( sqrt ` R ) x. y ) ) ) ) ) o. H ) ) = F ) $=
    wph vy cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co
      cmpt vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv
      cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH
      ccom ccom vx cA vx cv cF cfv cmpt cF wph vy cc0 c1 cabs cmin ccom cbl
      cfv co vy cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv
      cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy
      cv cmul co cmul co cmin co cdiv co cmul co cmpt vy cc0 c1 cabs cmin ccom
      cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv
      cmul co cmin co cdiv co cmul co cmpt cH ccom ccom vx cA vx cv vy cc0 c1
      cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR
      csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH ccom cfv vy cc0
      c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC vy cv cmul co cmul co cmin co cdiv co cmul co cmpt
      cfv cmpt vx cA vx cv cF cfv cmpt wph cc0 c1 cabs cmin ccom cbl cfv co
      cc0 c1 cabs cmin ccom cbl cfv co vy cc0 c1 cabs cmin ccom cbl cfv co vy
      cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co
      cmul co cmin co cdiv co cmul co cmpt wf cA cc0 c1 cabs cmin ccom cbl cfv
      co vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv
      cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH
      ccom wf vy cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmul co cmin co cdiv co
      cmul co cmpt vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv
      vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt
      cH ccom ccom vx cA vx cv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv
      cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cH ccom cfv vy cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmin co c1 c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmul co
      cmin co cdiv co cmul co cmpt cfv cmpt wceq wph vy cC c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co wph cR rmblxsrc.1 rmblxsrc.2 rmblxsrc.3
      rmrtre wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR
      rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmrtrp rpge0d wph cR rmblxsrc.1
      rmblxsrc.2 rmblxsrc.3 rmrate rmblxsrc.4 rmblxsrc.5 rmblf wph vx vy cA cC
      cR cF cH rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5
      rmblxsrc.6 rmblxsrc.7 rmblx.sq rmblxf vx vy cc0 c1 cabs cmin ccom cbl
      cfv co vy cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy cv
      cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vy
      cv cmul co cmul co cmin co cdiv co cmul co cmpt vy cc0 c1 cabs cmin ccom
      cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv
      cmul co cmin co cdiv co cmul co cmpt cH ccom cA cc0 c1 cabs cmin ccom
      cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co fcompt syl2anc wph vx cA vx
      cv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv
      cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH
      ccom cfv vy cc0 c1 cabs cmin ccom cbl cfv co vy cv c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC vy cv cmul co cmin co c1 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC vy cv cmul co cmul co cmin co cdiv co
      cmul co cmpt cfv vx cv cF cfv wph vx vy cA cC cR cF cH rmblxsrc.1
      rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5 rmblxsrc.6 rmblxsrc.7
      rmblx.sq rmblxpt mpteq2dva eqtrd wph vx cA cc0 c1 cabs cmin ccom cbl cfv
      co cF rmblxsrc.6 feqmptd eqtr4d $.
  rmblx.hol $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  $( A holomorphic square root gives a holomorphic correction by composition.
    $)
  rmblxhol $p |- ( ph -> A C_ dom ( CC _D ( ( y e. ( 0 ( ball ` ( abs o. - ) )
    1 ) |-> ( ( * ` C ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y
    ) ) ) ) ) o. H ) ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co
      cH vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv
      cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt wph
      vx cA cC cR cF cH rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5
      rmblxsrc.6 rmblxsrc.7 rmblx.sq rmblxroot wph vy cC cR rmblxsrc.1
      rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5 rmblgf rmblx.hol wph vy cC
      cR rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5 rmblghol
      rmancomp $.
  rmblxbase.1 $e |- ( ph -> 0 e. A ) $.
  rmblxbase.2 $e |- ( ph -> ( H ` 0 ) = ( sqrt ` R ) ) $.
  $( The positive root at the base point normalizes the correction. $)
  rmblx0 $p |- ( ph -> ( ( ( y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( * `
    C ) x. ( ( ( sqrt ` R ) - y ) / ( 1 - ( ( sqrt ` R ) x. y ) ) ) ) ) o. H )
    ` 0 ) = 0 ) $=
    wph cc0 vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv
      cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH
      ccom cfv cc0 cH cfv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR
      csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co
      cmul co cmpt cfv cR csqrt cfv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj
      cfv cR csqrt cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co
      cdiv co cmul co cmpt cfv cc0 wph cA cc0 c1 cabs cmin ccom cbl cfv co cc0
      vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vy cv cmin
      co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co cmpt cH wph vx
      cA cC cR cF cH rmblxsrc.1 rmblxsrc.2 rmblxsrc.3 rmblxsrc.4 rmblxsrc.5
      rmblxsrc.6 rmblxsrc.7 rmblx.sq rmblxroot rmblxbase.1 fvco3d wph cc0 cH
      cfv cR csqrt cfv vy cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt
      cfv vy cv cmin co c1 cR csqrt cfv vy cv cmul co cmin co cdiv co cmul co
      cmpt rmblxbase.2 fveq2d wph vy cC cR rmblxsrc.1 rmblxsrc.2 rmblxsrc.3
      rmblxsrc.4 rmblxsrc.5 rmblgs0 3eqtrd $.
$}
