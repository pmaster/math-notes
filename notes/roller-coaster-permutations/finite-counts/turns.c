/* Count all optimal permutations by their ordered sets of lowest-ranked positions.
   Reversing positions interchanges two half masks without changing the optimum.
   Each stored score is a 40-bit integer; path counts are computed at the end. */
#include <stdint.h>
#include <stddef.h>
extern void *calloc(size_t, size_t);
extern void free(void *);
extern int printf(const char *, ...);
extern int atoi(const char *);

typedef uint64_t u64;
typedef uint32_t u32;
static u32 n, half, odd, limit, reverse_half[65536];
static u64 offsets[65536];
static u32 *low;
static unsigned char *high;

static inline u64 value(u64 idx) {
    return low[idx] | ((u64)high[idx] << 32);
}
static inline u64 index_of(u32 a, u32 b, u32 center) {
    return ((a < b ? offsets[b]+a : offsets[a]+b) << odd) + center;
}
static inline u64 weight(u32 mask, u32 reversed, u32 pos) {
    u32 ml = (1u << pos)-1, mr = (1u << (n-1-pos))-1;
    u32 l = mask & ml, r = reversed & mr;
    return (u64)l*r + (u64)(ml-l)*(mr-r);
}
static inline u32 mask_for(u32 a, u32 b, u32 c) {
    return a | (c << half) | (reverse_half[b] << (half+odd));
}
static u64 optimal_paths(u32 a, u32 b, u32 c) {
    if (!(a|b|c)) return 1;
    u32 mask=mask_for(a,b,c), rev=mask_for(b,a,c);
    u64 best=value(index_of(a,b,c)), ways=0;
    for (u32 rest=a; rest; rest&=rest-1) {
        u32 bit=rest&-rest;
        if (value(index_of(a^bit,b,c))+weight(mask,rev,__builtin_ctz(bit))==best)
            ways+=optimal_paths(a^bit,b,c);
    }
    for (u32 rest=b; rest; rest&=rest-1) {
        u32 bit=rest&-rest;
        if (value(index_of(a,b^bit,c))+weight(rev,mask,__builtin_ctz(bit))==best)
            ways+=optimal_paths(a,b^bit,c);
    }
    if (c && value(index_of(a,b,0))+weight(mask,rev,half)==best)
        ways+=optimal_paths(a,b,0);
    return ways;
}
int main(int argc, char **argv) {
    if (argc!=2) return 1;
    n=atoi(argv[1]);
    if(n<3 || n>32) return 2;
    half=n/2; odd=n%2; limit=1u << half;
    u64 slots=(((u64)limit*(limit+1))/2) << odd;
    low=calloc(slots,sizeof(*low)); high=calloc(slots,sizeof(*high));
    if (!low || !high) return 3;
    for (u32 i=0; i<limit; ++i) {
        offsets[i]=(u64)i*(i+1)/2;
        reverse_half[i]=(reverse_half[i/2]>>1) | ((i%2)<<(half-1));
    }
    for (u32 b=0; b<limit; ++b) for (u32 a=0; a<=b; ++a) {
        for (u32 c=0;c<=odd;++c) {
            u64 base=offsets[b]<<odd, idx=base+((u64)a<<odd)+c, best=0;
            u32 mask=mask_for(a,b,c), rev=mask_for(b,a,c);
            for (u32 rest=a; rest; rest&=rest-1) {
                u32 bit=rest&-rest;
                u64 v=value(idx-((u64)bit<<odd))+weight(mask,rev,__builtin_ctz(bit));
                if(v>best) best=v;
            }
            for (u32 rest=b; rest; rest&=rest-1) {
                u32 bit=rest&-rest;
                u64 v=value(index_of(a,b^bit,c))+weight(rev,mask,__builtin_ctz(bit));
                if(v>best) best=v;
            }
            if(c) {
                u64 v=value(idx-1)+weight(mask,rev,half);
                if(v>best) best=v;
            }
            low[idx]=(u32)best; high[idx]=(unsigned char)(best>>32);
        }
    }
    u64 total=value(slots-1) + (1ULL<<n)-1-n-n*(n-1)/2;
    u64 count=optimal_paths(limit-1,limit-1,odd);
    printf("%u %llu %llu\n", n, (unsigned long long)total, (unsigned long long)count);
    free(low); free(high);
    return 0;
}
