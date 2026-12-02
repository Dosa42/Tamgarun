#include <stdio.h>
#include <stdint.h>
#include <string.h>
uint64_t hz_mul_u32_u64(uint32_t,uint32_t);
uint32_t hz_mul_u16_u32(uint16_t,uint16_t);
int32_t hz_mul_u16_i32(uint16_t,uint16_t);
int32_t hz_mul_i16_i32(int16_t,int16_t);
int32_t hz_mul_i32_i32(int32_t,int32_t);
int32_t hz_sar_i32(int32_t,uint32_t);
int32_t hz_sar_i32_c16(int32_t);
int64_t hz_sar_i64_expr(int64_t,int64_t);
int64_t hz_sar_i64_var(int64_t);
uint32_t hz_store_u8(uint32_t);
uint32_t hz_store_u16(uint32_t);
int32_t hz_store_i16(int32_t);
uint32_t hz_local_u16(uint32_t);
int32_t hz_local_i16(int32_t);
int32_t hz_mod_i32(int32_t,int32_t);
int32_t hz_div_i32(int32_t,int32_t);
int32_t hz_neg_i32(int32_t);
int32_t hz_lt_i32(int32_t,int32_t);
uint64_t hz_add_u32_wrap(uint32_t,uint32_t);
int32_t hz_mont(int32_t);
int32_t hz_barrett(int16_t);
int64_t hz_cast(int32_t);
extern uint8_t hz_b8[4]; extern uint16_t hz_b16[4]; extern int16_t hz_i16[4];
/* ABI-legal caller: upper 32 bits of Wn are unspecified; simulate garbage */
typedef uint64_t (*u64fn2)(uint64_t,uint64_t);
typedef uint64_t (*u64fn1)(uint64_t);
static int fails=0;
#define CHK(name,got,exp) do{ long long g=(long long)(got), e=(long long)(exp); printf("%-44s got=%-22lld C=%-22lld %s\n",name,g,e,g==e?"OK":"MISMATCH"); if(g!=e)fails++; }while(0)
static int16_t c_mont(int32_t a){ int16_t t=(int16_t)a*(int16_t)-3327; return (int16_t)((a-(int32_t)t*3329)>>16);}
static int16_t c_barrett(int16_t a){ int16_t v=20159; int16_t t=((int32_t)v*a+(1<<25))>>26; t*=3329; return a-t;}
int main(void){
  CHK("U32*U32->U64 (0xFFFFFFFF*2)", hz_mul_u32_u64(0xFFFFFFFFu,2), (uint64_t)(uint32_t)(0xFFFFFFFFu*2u));
  CHK("U32*U32->U64 (65536*65536)", hz_mul_u32_u64(65536,65536), (uint64_t)(uint32_t)(65536u*65536u));
  CHK("U32*U32->U64 (3*5)", hz_mul_u32_u64(3,5), 15);
  CHK("U16*U16->U32 (65535*65535)", hz_mul_u16_u32(65535,65535), (uint32_t)(65535*65535u));
  CHK("U16*U16->INT32 (65535*65535) [C:int UB/wrap]", hz_mul_u16_i32(65535,65535), (int32_t)(uint32_t)(65535u*65535u));
  CHK("I16*I16->INT32 (-32768*-32768)", hz_mul_i16_i32(-32768,-32768), (int32_t)(-32768)*(-32768));
  CHK("I16*I16->INT32 (-3329*1234)", hz_mul_i16_i32(-3329,1234), -3329*1234);
  CHK("I32*I32->INT32 (100000*100000 wrap)", hz_mul_i32_i32(100000,100000), (int32_t)(uint32_t)(100000u*100000u));
  CHK("INT32 >> n (-100000>>16)", hz_sar_i32(-100000,16), -100000>>16);
  CHK("INT32 >> 16 const (-1>>16)", hz_sar_i32_c16(-1), -1>>16);
  CHK("INT32 >> 16 const (-3329*7>>16)", hz_sar_i32_c16(-3329*7), (-3329*7)>>16);
  CHK("INT64 (a+b)>>3 (-100+-4)", hz_sar_i64_expr(-100,-4), (-104LL)>>3);
  CHK("INT64 a>>3 (-104)", hz_sar_i64_var(-104), (-104LL)>>3);
  memset(hz_i16,0,8);
  CHK("U8 array store trunc (0x1FF)", hz_store_u8(0x1FF), 0xFF);
  CHK("U16 array store trunc (0x12345)", hz_store_u16(0x12345), 0x2345);
  printf("   after hz_b16[1]=0x12345: hz_b16={%u,%u,%u,%u} hz_i16={%d,%d,%d,%d}\n",hz_b16[0],hz_b16[1],hz_b16[2],hz_b16[3],hz_i16[0],hz_i16[1],hz_i16[2],hz_i16[3]);
  CHK("I16 array store trunc (70000)", hz_store_i16(70000), (int16_t)70000);
  CHK("U16 local trunc (0x12345)", hz_local_u16(0x12345), 0x2345);
  CHK("I16 local trunc (40000)", hz_local_i16(40000), (int16_t)40000);
  CHK("INT32 % (-7 % 3)", hz_mod_i32(-7,3), -7%3);
  CHK("INT32 % (-3330 % 3329)", hz_mod_i32(-3330,3329), -3330%3329);
  CHK("INT32 / (-7/2)", hz_div_i32(-7,2), -7/2);
  CHK("INT32 neg (5)", hz_neg_i32(5), -5);
  CHK("INT32 neg (INT32_MIN) [C:UB, wrap]", hz_neg_i32(INT32_MIN), INT32_MIN);
  CHK("INT32 < (-1<1)", hz_lt_i32(-1,1), 1);
  CHK("U32 add wrap (0xFFFFFFFF+1)->U32 ret U64", hz_add_u32_wrap(0xFFFFFFFFu,1), 0);
  CHK("montgomery_reduce(123456789)", hz_mont(123456789), c_mont(123456789));
  CHK("montgomery_reduce(-5000000)", hz_mont(-5000000), c_mont(-5000000));
  CHK("barrett_reduce(32767)", hz_barrett(32767), c_barrett(32767));
  CHK("barrett_reduce(-32768)", hz_barrett(-32768), c_barrett(-32768));
  CHK("(INT64)x cast (-5)", hz_cast(-5), -5);
  /* ABI: caller may leave garbage in upper 32 bits of W regs */
  u64fn2 f=(u64fn2)hz_mul_u32_u64;
  CHK("ABI garbage-hi U32*U32 (hi=0xDEAD) 3*5", f(0xDEAD00000003ULL,0xBEEF00000005ULL), 15);
  u64fn2 gm=(u64fn2)hz_mod_i32; /* LDRSW from spilled X0 reads low word -> ok? */
  CHK("ABI garbage-hi INT32 % (-7%3)", (int32_t)gm(0xDEAD00000000ULL|(uint32_t)-7,0xBEEF00000003ULL), -1);
  u64fn2 h2=(u64fn2)hz_mul_u16_u32;
  CHK("ABI garbage-hi U16*U16 (2*3, hi bits 0xFFFF0000)", (uint32_t)h2(0xFFFF0002ULL,0x3ULL), 6);
  printf("FAILS=%d\n",fails);
  return 0;
}
