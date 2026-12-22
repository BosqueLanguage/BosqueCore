#include "./page_table.h"

#include "./alloc.h"

#define PAGE_PRESENT ((void*)1)

namespace ᐸRuntimeᐳ
{
	PageTable::PageTable(): root(nullptr)
	{
		this->root = (void**)g_support_page_manager.allocate();
	}

	//
	// not the biggest fan here, as it seems to be just the same piece of code with
	// two changes used twice
	// is there any way i can make some sorta iterator through the page table so
	// i dont duplicate myself?
	//

	void PageTable::insert(void* addr)
	{
		//
		// TODO: it seems insertion is the hottest function of the page table
		// and still needs further optimization to be viable
		// 1. looks like the comparison of itr[idx] is a hot path so we may want
		//    to modify the loop structure and analyze perf impacts
		// 2. a caching opportunity is to store a pointer to the last fetched
		//    page (or possibly last N) and the last address inserted into the 
		//    table such that when a new insertion occurs we can check if the
		//    path will be the same as our cached path and if so skip the entire
		//    table walk
		//
		const uintptr_t naddr = (uintptr_t)addr;
		size_t shift = PageTable::VIRTUAL_ADDR_SIZE - PageTable::BITS_PER_LEVEL;
		size_t idx = PageTable::index(naddr, shift);

		void** itr = this->root;
		for(size_t i = PageTable::NLEVELS - 1; i > 0; i--) {
			if(itr[idx] == nullptr) {
				itr[idx] = g_support_page_manager.allocate();
			}

			itr = (void**)itr[idx];
			shift -= PageTable::BITS_PER_LEVEL;
			idx = PageTable::index(naddr, shift);
		}

		itr[idx] = PAGE_PRESENT;
	}

	bool PageTable::contains(void* addr) const
	{
		const uintptr_t naddr = (uintptr_t)addr;
		size_t shift = PageTable::VIRTUAL_ADDR_SIZE - PageTable::BITS_PER_LEVEL;
		size_t idx = PageTable::index(naddr, shift);
		
		void** itr = this->root;
		for(size_t i = PageTable::NLEVELS - 1; i > 0; i--) {
			if(itr[idx] == nullptr) {
				return false;
			}

			itr = (void**)itr[idx];
			shift -= PageTable::BITS_PER_LEVEL;
			idx = PageTable::index(naddr, shift);
		}

		return itr[idx] == PAGE_PRESENT;
	}
}
